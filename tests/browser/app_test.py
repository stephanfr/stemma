#!/usr/bin/env python3
"""The browser application, used by several people at once in a real browser.

usage: app_test.py PROGRAMS [TEST...]     with DATABASE_URL set

PROGRAMS is the directory with stemma-server, stemma-worker and stemma. Every
test has a workspace of its own on one server. STEMMA_PICTURES names a directory
for pictures of the pages. Needs `tools/install-tools.sh browser`.
"""

import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
import urllib.error
import urllib.request
import uuid
from pathlib import Path

sys.path.insert(0, "/opt/playwright/python")
from playwright.sync_api import expect, sync_playwright  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
BROWSER = "/opt/playwright/chromium/chrome-headless-shell"
PASSWORD = "correct horse battery staple"
EVIL = "<img src=x onerror=\"window.hacked=1\"><script>window.hacked=1</script>"
PEOPLE = {
    "ada": "author", "ben": "approver", "cleo": "author", "vic": "viewer", "root": "admin",
}
PROGRAMS = None


def fenced(text):
    return f"```stemma\n{text}\n```\n"


CHAPTER = "# Small functions\n\nNothing is *hidden* here.\n\n" + fenced(
    "contract fixed.both(a: uint32, b: uint32)\n  returns false")


class Site:
    """One server and one worker for all tests."""

    def __init__(self):
        self.directory = tempfile.TemporaryDirectory(prefix="stemma-browser-")
        self.work = Path(self.directory.name)
        self.database = "browser_" + uuid.uuid4().hex
        self.sql(f'CREATE DATABASE "{self.database}"')
        base, _, parameters = os.environ["DATABASE_URL"].partition("?")
        self.env = dict(os.environ)
        self.env["DATABASE_URL"] = f"{base.rsplit('/', 1)[0]}/{self.database}?{parameters}"
        for name in PEOPLE:
            shown = EVIL if name == "cleo" else name.capitalize()
            self.run("stemma-server", "add-user", self.email(name), "--name", shown, input=PASSWORD)
        token = self.work / "token"
        self.server = subprocess.Popen(
            [PROGRAMS / "stemma-server", "serve", "--listen", "127.0.0.1:0",
             "--worker-token-file", token], env=self.env, stdout=subprocess.PIPE, text=True)
        self.url = self.server.stdout.readline().split()[-1]
        self.worker = subprocess.Popen(
            [PROGRAMS / "stemma-worker", "--server", self.url, "--token-file", token],
            env=self.env, stdout=subprocess.DEVNULL)
        for name in PEOPLE:
            self.cli(name, "sign-in", self.url, "--email", self.email(name), input=PASSWORD)
        self.revisions = self.repository()

    @staticmethod
    def email(name):
        return f"{name}@example.com"

    @staticmethod
    def sql(command):
        psql = Path(os.environ.get("POSTGRES_BIN", "/usr/lib/postgresql/18/bin")) / "psql"
        subprocess.run([psql, os.environ["DATABASE_URL"], "-qc", command], check=True)

    def run(self, program, *args, input="", env=None):
        done = subprocess.run([PROGRAMS / program, *args], input=input, text=True,
                              capture_output=True, env=env or self.env, cwd=self.work)
        assert done.returncode == 0, f"{program} {args}: {done.stdout}{done.stderr}"
        return done.stdout

    def cli(self, name, *args, input=""):
        env = dict(self.env, STEMMA_SESSION=str(self.work / f"{name}.json"))
        return self.run("stemma", *args, input=input, env=env)

    def api(self, name, method, path, body=None):
        """A request without the application, for what it does not offer."""
        session = json.loads((self.work / f"{name}.json").read_text())
        request = urllib.request.Request(
            self.url + path, method=method, data=json.dumps(body).encode() if body else None,
            headers={"authorization": "Bearer " + session["token"]})
        try:
            with urllib.request.urlopen(request) as answer:
                return answer.status, json.load(answer)
        except urllib.error.HTTPError as error:
            with error:
                return error.code, json.load(error)

    def repository(self):
        """Two revisions: in the second, `fixed.both` has another name."""
        place = self.work / "code"
        place.mkdir()
        git = ["git", "-C", place, "-c", "user.name=t", "-c", "user.email=t@example.com"]
        subprocess.run([*git, "init", "-q"], check=True)
        code = (ROOT / "tests/core/contracts.core").read_text()
        revisions = []
        for name in ["fixed.both", "better.both"]:
            lines = [f"// line {n}" for n in range(1, 40)]
            lines[2] = f"bool {name}(u32 a, u32 b) {{ return false; }} // {EVIL}"
            (place / "x").write_text("\n".join(lines) + "\n")
            subprocess.run([*git, "add", "x"], check=True)
            subprocess.run([*git, "commit", "-qm", name], check=True)
            head = subprocess.run([*git, "rev-parse", "HEAD"], check=True, capture_output=True,
                                  text=True).stdout.strip()
            text = code.replace('revision ""', f'revision "{head}"').replace("fixed.both", name)
            (self.work / f"{head}.core").write_text(text)
            revisions.append(head)
        # What is not committed must not be shown.
        (place / "x").write_text("not committed\n")
        return revisions

    def workspace(self):
        name = "w" + uuid.uuid4().hex[:8]
        self.run("stemma-server", "add-workspace", name, "--admin", self.email("root"))
        for person, role in PEOPLE.items():
            if role != "admin":
                self.cli("root", "workspace", "set-member", name, self.email(person), role)
        self.cli("root", "workspace", "add-repo", name, "code", "https://example.com/code")
        self.send(name, self.revisions[0])
        return name

    def send(self, workspace, revision):
        self.cli("ada", "package", "send", f"{revision}.core", f"{workspace}/code",
                 "--source", str(self.work / "code"))

    def commit(self, workspace, person, text, *more, chapter="small", branch="main"):
        where = ["-w", workspace, "--branch", branch]
        listed = f"/workspaces/{workspace}/branches/{branch}/chapters"
        if chapter in self.api(person, "GET", listed)[1]["chapters"]:
            self.cli(person, "spec", "get", chapter, "--out", "chapter.md", *where)
        (self.work / "chapter.md").write_text(text)
        self.cli(person, "spec", "put", chapter, "chapter.md", *where)
        self.cli(person, "spec", "commit", "-m", "by the command line", *more, *where)

    def close(self):
        for process in (self.worker, self.server):
            process.terminate()
            process.wait()
        self.server.stdout.close()
        self.sql(f'DROP DATABASE "{self.database}" WITH (FORCE)')
        self.directory.cleanup()


class AppTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.site = Site()
        cls.addClassCleanup(cls.site.close)
        cls.playwright = sync_playwright().start()
        cls.addClassCleanup(cls.playwright.stop)
        cls.browser = cls.playwright.chromium.launch(executable_path=BROWSER)
        cls.addClassCleanup(cls.browser.close)

    def setUp(self):
        self.wrong = []
        self.w = self.site.workspace()

    def tearDown(self):
        self.assertEqual(self.wrong, [], "errors in the browser")

    def person(self, name, **options):
        """Someone at a browser of their own, signed in."""
        context = self.browser.new_context(base_url=self.site.url, **options)
        self.addCleanup(context.close)
        page = context.new_page()
        page.set_default_timeout(15000)
        page.on("pageerror", lambda e: self.wrong.append(f"{name}: {e}"))
        # A refused request is reported too, and some tests want one.
        page.on("console", lambda m: self.wrong.append(f"{name}: {m.text}")
                if m.type == "error" and "Failed to load resource" not in m.text else None)
        page.goto("/")
        page.get_by_label("Email address").fill(self.site.email(name))
        page.get_by_label("Password").fill(PASSWORD)
        page.get_by_role("button", name="Sign in").click()
        page.get_by_role("link", name=self.w).click()
        expect(page.get_by_role("heading", name="Chapters")).to_be_visible()
        return page

    def open(self, page, *parts, branch="main"):
        address = "#/" + "/".join(["w", self.w, branch, *parts])
        page.goto("/" + address)
        # The page before it can still be there for a moment.
        page.locator(f'main[data-open="{address}"]').wait_for()

    def picture(self, page, name):
        if directory := os.environ.get("STEMMA_PICTURES"):
            page.screenshot(path=f"{directory}/{name}.png", full_page=True)

    @staticmethod
    def item(page, name):
        return page.locator(f'[data-name="{name}"]')

    @staticmethod
    def stands(item, badge):
        """Exactly this badge: “not approved” has “proved” in it."""
        expect(item.locator(".standing").get_by_text(badge, exact=True)).to_be_visible()

    def start(self, text=CHAPTER):
        self.site.commit(self.w, "ada", text, "--code", f"code={self.site.revisions[0]}")

    def test_write_check_commit_review_approve(self):
        """What M6 has to do: two people, and nothing but the browser."""
        self.site.commit(self.w, "ada", "# Start\n", "--code", f"code={self.site.revisions[0]}",
                         chapter="start")
        ada, ben = self.person("ada"), self.person("ben")

        # Ada writes a contract. The preview follows, with English and the code.
        ada.get_by_label("Name of the new chapter").fill("small")
        ada.get_by_role("button", name="New chapter").click()
        text = ada.get_by_label("Text of the chapter")
        wrong = CHAPTER.replace("returns false", "returns true")
        text.fill(wrong.replace("returns true", "retuns true"))
        expect(ada.get_by_role("alert")).to_contain_text("7:3: expected a part of the contract")
        text.fill(wrong)
        both = self.item(ada, "fixed.both")
        expect(both).to_contain_text("In other words")
        expect(both).to_contain_text("bool fixed.both(u32 a, u32 b) { return false; }")
        self.stands(both, "not checked")
        expect(ada.get_by_role("alert")).to_be_empty()

        # The code does something else, and she sees with which numbers.
        ada.get_by_role("button", name="Check").click()
        self.stands(both, "refuted")
        expect(both).to_contain_text(re.compile(r"false for a = \d+.*, b = \d+"))
        self.picture(ada, "refuted")
        # Corrected, it is proved.
        text.fill(CHAPTER)
        self.stands(both, "not checked")
        ada.get_by_role("button", name="Check").click()
        self.stands(both, "proved")
        expect(both.get_by_role("heading", name="Examples")).to_be_visible()
        expect(both.locator(".samples tbody tr").first).to_contain_text("false")
        self.picture(ada, "proved")

        # Until she commits, it is hers alone.
        ben.reload()
        expect(ben.get_by_role("heading", name="Chapters")).to_be_visible()
        expect(ben.locator("main")).not_to_contain_text("fixed.both")
        ada.get_by_role("button", name="Review and commit").click()
        expect(self.item(ada, "fixed.both")).to_contain_text("your draft")
        self.picture(ada, "drafts")
        ada.get_by_label("What this commit does").fill("Say what both does")
        ada.get_by_role("button", name="Commit").click()

        # She asks Ben, and only people who may approve are offered.
        expect(ada.get_by_role("heading", name="Ask for a review")).to_be_visible()
        expect(ada.get_by_label("fixed.both")).to_be_checked()
        expect(ada.locator("main")).not_to_contain_text(self.site.email("vic"))
        ada.get_by_label("Ben (").check()
        ada.get_by_label("Message").fill("Is false right?")
        ada.get_by_role("button", name="Ask for a review").click()
        expect(ada.locator(".approvals")).to_contain_text("not yet")
        expect(ada.get_by_role("button", name="Approve")).to_have_count(0)

        # Ben sees all that he needs, and approves in two steps.
        ben.get_by_role("link", name="Reviews").click()
        expect(ben.locator("main")).to_contain_text("You have been asked.")
        ben.get_by_role("link", name="fixed.both").click()
        both = self.item(ben, "fixed.both")
        for part in ["In other words", "Examples", "bool fixed.both(", "Proved: the code does"]:
            expect(both).to_contain_text(part)
        expect(ben.locator("main")).to_contain_text("Is false right?")
        both.get_by_role("button", name="Approve…").click()
        self.stands(both, "not approved")
        self.picture(ben, "review")
        both.get_by_role("button", name="Yes, approve as Ben").click()
        expect(ben.locator(".approvals .good")).to_have_text("approved")
        expect(both.get_by_role("button", name="Withdraw my approval")).to_be_visible()

        ada.reload()
        expect(ada.locator(".approvals .good")).to_have_text("approved")
        expect(ada.locator("main")).to_contain_text("1 of 1 approved")
        self.picture(ada, "approved")
        ada.get_by_role("button", name="Close this request").click()
        expect(ada.locator("main")).to_contain_text("Closed by Ada")
        ada.get_by_role("link", name="Chapters").click()
        ada.get_by_role("link", name="fixed.both").click()
        both = self.item(ada, "fixed.both")
        expect(both).to_be_in_viewport()
        expect(both.locator(".standing")).to_have_text(re.compile("^proved *approved$"))
        self.picture(ada, "chapter")

    def test_requirements_and_what_is_taken_on_trust(self):
        """A requirement stands as its contracts do, and has an approval of its own."""
        rules = fenced(
            "contract doubled(n: uint32)\n  requires n < 2^31\n  returns uint32(2 * n)\n"
            '  assumed because "someone said so"\n'
            'requirement "Rule 1"\n  says "It is never true"\n  met by fixed.both\n'
            'requirement "Rule 2"\n  says "It doubles"\n  met by doubled\n'
            'requirement "Rule 3"\n  says "It triples"\n  met by fixed.both, tripled\n'
            'requirement "Rule 4"\n  says "It is quick"\n  not met because "nobody has measured it"')
        # Answers are shared, so the other tests must not ask the same.
        chapter = CHAPTER.replace("  returns", "  requires a < 2^20\n  returns")
        self.start(chapter + "\n" + rules)
        self.site.cli("ada", "prove", "-w", self.w)
        ben = self.person("ben")
        ben.get_by_role("link", name="Requirements").click()
        group = lambda name: ben.locator(f'[data-group="{name}"]')
        expect(group("Proved")).to_contain_text("Rule 1")
        expect(group("Assumed")).to_contain_text("Rule 2")
        expect(group("Not proved")).to_contain_text("tripled has no contract")
        expect(group("Not met, on purpose")).to_contain_text("nobody has measured it")
        expect(group("Taken on trust")).to_contain_text("doubled, because someone said so")
        self.picture(ben, "requirements")

        def approve(name):
            here = self.item(ben, name)
            here.get_by_role("button", name="Approve…").click()
            here.get_by_role("button", name="Yes, approve as Ben").click()
            self.stands(here, "approved")

        ben.get_by_role("link", name="Rule 1").click()
        rule = self.item(ben, "Rule 1")
        expect(rule).to_contain_text("Rule 1 asks for this: It is never true.")
        expect(rule).to_contain_text("Always, it returns false.")
        approve("Rule 1")
        approve("fixed.both")
        # The requirement says something else, and the contract does not.
        changed = chapter + "\n" + rules.replace("It is never true", "It is always false")
        self.site.commit(self.w, "ada", changed)
        ben.reload()
        self.stands(self.item(ben, "Rule 1"), "approval lapsed")
        self.stands(self.item(ben, "fixed.both"), "approved")
        approve("Rule 1")
        # With another contract it has to be looked at again.
        changed = changed.replace("  returns false", "  when a == 1:  returns false\n  otherwise:  returns false")
        self.site.commit(self.w, "ada", changed)
        ben.reload()
        self.stands(self.item(ben, "Rule 1"), "approval lapsed")
        self.stands(self.item(ben, "fixed.both"), "approval lapsed")

    def test_viewers_only_read(self):
        self.start()
        vic = self.person("vic")
        self.open(vic, "read", "small")
        expect(self.item(vic, "fixed.both")).to_contain_text("In other words")
        expect(vic.get_by_role("button")).to_have_text(["Sign out"])
        for page in ["edit/small", "drafts"]:
            self.open(vic, *page.split("/"))
            expect(vic.locator("main .warning")).to_contain_text("Only authors")
        for view in ["reviews", "lapsed", "merge", "code"]:
            self.open(vic, view)
            expect(vic.locator("main h1")).to_be_visible()
            expect(vic.get_by_role("button")).to_have_text(["Sign out"])
        # The application only hides what the server refuses anyway.
        branch = f"/workspaces/{self.w}/branches/main"
        for path in ["/notices", "/reviews"]:
            method = "GET" if path == "/notices" else "POST"
            body = None if method == "GET" else {"message": "m", "items": {}, "people": []}
            status, _ = self.site.api("vic", method, branch + path, body)
            self.assertIn(status, (400, 403), path)
        self.assertEqual(self.site.api("vic", "POST", branch + "/prove", {"drafts": True})[0], 403)

    def test_text_from_users_never_becomes_markup(self):
        text = f"# Title {EVIL}\n\n{EVIL}\n\n[x](javascript:window.hacked=1)\n\n" + fenced(
            f"# {EVIL}\ncontract fixed.both(a: uint32, b: uint32)\n  returns false")
        self.start(text)
        self.site.commit(self.w, "cleo", text.replace("returns false", "returns true"))
        ben = self.person("ben")
        for page in ["contents", "read/small", "reviews", "lapsed", "merge", "code"]:
            self.open(ben, *page.split("/"))
            expect(ben.locator("main h1").first).to_be_visible()
            self.assertEqual(ben.locator("main img, main script").count(), 0, page)
        self.open(ben, "read", "small")
        # It is there, as text: in the prose, the contract and the code.
        self.assertGreaterEqual(ben.locator("main").inner_text().count("<script>"), 4)
        cleo = self.person("cleo")
        self.open(cleo, "edit", "small")
        cleo.get_by_label("Text of the chapter").fill(text + EVIL)
        cleo.get_by_role("button", name="Keep draft").click()
        expect(cleo.locator("#said")).to_contain_text("Kept.")
        self.open(ben, "contents")
        self.open(ben, "edit", "small")
        # Her name is in the notice.
        expect(ben.locator(".notice").first).to_contain_text("<script>")
        for page in (ben, cleo):
            self.assertIsNone(page.evaluate("window.hacked ?? null"))

    def test_the_session_stays_in_the_tab(self):
        ada = self.person("ada")
        self.assertEqual(ada.context.cookies(), [])
        self.assertEqual(ada.evaluate("localStorage.length"), 0)
        other = ada.context.new_page()
        other.goto("/")
        expect(other.get_by_role("heading", name="Sign in")).to_be_visible()
        answer = ada.request.get("/")
        policy = answer.headers["content-security-policy"]
        self.assertIn("script-src 'self';", policy)
        self.assertNotIn("unsafe", policy)
        ada.get_by_role("button", name="Sign out").click()
        expect(ada.get_by_role("heading", name="Sign in")).to_be_visible()
        self.assertEqual(ada.evaluate("sessionStorage.length"), 0)
        ada.get_by_label("Email address").fill(self.site.email("ada"))
        ada.get_by_label("Password").fill("wrong")
        ada.get_by_role("button", name="Sign in").click()
        expect(ada.locator("#said")).to_contain_text("wrong")

    def test_two_people_change_the_same_contract(self):
        self.start()
        ada, ben = self.person("ada"), self.person("ben")
        for page, what in ((ada, "0 == 1"), (ben, "1 == 2")):
            self.open(page, "edit", "small")
            page.get_by_label("Text of the chapter").fill(
                CHAPTER.replace("returns false", f"returns {what}"))
            page.get_by_role("button", name="Keep draft").click()
            expect(page.locator("#said")).to_contain_text("Kept.")
        # Each hears of the other, and not what they wrote.
        self.open(ada, "drafts")
        expect(ada.locator(".notice")).to_contain_text("Ben has a draft of fixed.both")
        expect(ada.locator("main")).not_to_contain_text("1 == 2")

        self.open(ben, "drafts")
        ben.get_by_label("What this commit does").fill("First")
        ben.get_by_role("button", name="Commit").click()
        expect(ben.get_by_role("heading", name="Ask for a review")).to_be_visible()

        # Ada is second. Nothing is written until she has seen both.
        ada.get_by_label("What this commit does").fill("Second")
        ada.get_by_role("button", name="Commit").click()
        expect(ada.locator("#said.wrong")).to_contain_text("the branch has moved")
        ada.reload()
        both = self.item(ada, "fixed.both")
        expect(both.locator(".beside .gone")).to_contain_text("0 == 1")
        expect(both.locator(".beside .come")).to_contain_text("1 == 2")
        self.picture(ada, "conflict")
        send = ada.get_by_role("button", name="Use these choices")
        expect(send).to_be_disabled()
        both.get_by_label("Your draft").check()
        send.click()
        expect(ada.get_by_role("heading", name="My drafts")).to_be_visible()
        expect(self.item(ada, "fixed.both").locator(".gone")).to_contain_text("1 == 2")
        ada.get_by_label("What this commit does").fill("Second")
        ada.get_by_role("button", name="Commit").click()
        expect(ada.get_by_role("heading", name="Ask for a review")).to_be_visible()
        self.open(ada, "read", "small")
        expect(self.item(ada, "fixed.both").locator(".spec")).to_contain_text("0 == 1")

    def test_branches_are_merged_side_by_side(self):
        self.start()
        self.site.api("ada", "POST", f"/workspaces/{self.w}/branches",
                      {"name": "side", "from": "main"})
        self.site.commit(self.w, "ada", CHAPTER.replace("returns false", "returns 1 == 2")
                         .replace("*hidden*", "secret"), branch="side")
        self.site.commit(self.w, "ben", CHAPTER.replace("returns false", "returns 0 == 1"))
        ada = self.person("ada")
        self.open(ada, "merge")
        ada.get_by_role("link", name="See what it would bring to main").click()
        expect(self.item(ada, "fixed.both").locator(".gone")).to_contain_text("0 == 1")
        expect(self.item(ada, "fixed.both").locator(".come")).to_contain_text("1 == 2")
        expect(ada.locator("main")).to_contain_text("Nothing is secret here.")
        merge = ada.get_by_role("button", name="Merge into main")
        expect(merge).to_be_disabled()
        self.item(ada, "fixed.both").get_by_label("side").check()
        self.picture(ada, "merge")
        merge.click()
        expect(ada.get_by_role("heading", name="Chapters")).to_be_visible()
        self.open(ada, "read", "small")
        expect(ada.locator("main")).to_contain_text("Nothing is secret here.")
        expect(self.item(ada, "fixed.both").locator(".spec")).to_contain_text("1 == 2")

    def test_an_approval_lapses_and_is_given_again(self):
        self.start(CHAPTER.replace("contract", "define no = 1 == 2\ncontract")
                   .replace("returns false", "returns no"))
        ben = self.person("ben")
        self.open(ben, "read", "small")
        both = self.item(ben, "fixed.both")
        both.get_by_role("button", name="Approve…").click()
        # Changed meanwhile: what he saw is not what is there, so it is refused.
        text = CHAPTER.replace("contract", "define no = 2 == 3\ncontract")
        text = text.replace("returns false", "returns no")
        self.site.commit(self.w, "ada", text)
        both.get_by_role("button", name="Yes, approve as Ben").click()
        expect(ben.locator("#said.wrong")).to_contain_text("changed since you looked at it")
        ben.reload()
        both.get_by_role("button", name="Approve…").click()
        both.get_by_role("button", name="Yes, approve as Ben").click()
        self.stands(both, "approved")

        # Only the definition changes, but the approval was for both.
        self.site.commit(self.w, "ada", text.replace("2 == 3", "3 == 4"))
        self.open(ben, "lapsed")
        both = self.item(ben, "fixed.both")
        expect(both.locator(".gone")).to_contain_text("2 == 3")
        expect(both.locator(".come")).to_contain_text("3 == 4")
        self.picture(ben, "lapsed")
        both.get_by_role("button", name="Approve…").click()
        both.get_by_role("button", name="Yes, approve as Ben").click()
        expect(ben.locator("main")).to_contain_text("Every approval still counts.")

    def test_the_code_moves_and_the_contract_follows(self):
        self.start()
        ben = self.person("ben")
        self.open(ben, "read", "small")
        ben.get_by_role("button", name="Approve…").click()
        ben.get_by_role("button", name="Yes, approve as Ben").click()
        expect(ben.get_by_role("button", name="Withdraw my approval")).to_be_visible()

        # The function has another name in the next revision.
        self.site.send(self.w, self.site.revisions[1])
        ada = self.person("ada")
        ada.get_by_role("link", name="Code").click()
        ada.get_by_role("link", name="See what it would change").click()
        both = self.item(ada, "fixed.both")
        expect(both).to_contain_text("moved: the same code under another name")
        expect(both).to_contain_text("It does not fit the new code")
        expect(both.locator(".gone").first).to_contain_text("bool fixed.both(")
        expect(both.locator(".come").first).to_contain_text("bool better.both(")
        self.picture(ada, "moved")
        # Nothing happens until someone says that it is the same.
        both.get_by_role("button", name="It is the same").click()
        both = self.item(ada, "better.both")
        expect(both).not_to_contain_text("does not fit")
        ada.get_by_role("button", name="Use this revision for my next commit").click()
        expect(ada.locator("main")).to_contain_text("The commit moves code to")
        ada.get_by_role("button", name="Check").click()
        self.stands(self.item(ada, "better.both"), "proved")
        ada.get_by_label("What this commit does").fill("Follow the code")
        ada.get_by_role("button", name="Commit").click()
        expect(ada.get_by_role("heading", name="Ask for a review")).to_be_visible()

        # It is still the same item, so its approval has lapsed and is not lost.
        self.open(ben, "lapsed")
        both = self.item(ben, "better.both")
        expect(both.locator(".gone")).to_contain_text("fixed.both")
        expect(both.locator(".come")).to_contain_text("better.both")

    def test_unsaved_text_is_not_lost_by_accident(self):
        self.start()
        ada = self.person("ada")
        self.open(ada, "edit", "small")
        text = ada.get_by_label("Text of the chapter")
        text.fill(CHAPTER + "\nMore.\n")
        answers = ["dismiss", "accept"]
        ada.on("dialog", lambda d: getattr(d, answers.pop(0))())
        with ada.expect_event("dialog"):
            ada.get_by_role("link", name="Reviews").click()
        expect(ada).to_have_url(re.compile("/edit/small$"))
        expect(text).to_have_value(CHAPTER + "\nMore.\n")
        with ada.expect_event("dialog"):
            ada.get_by_role("link", name="Reviews").click()
        expect(ada.get_by_role("heading", name="Reviews")).to_be_visible()


if __name__ == "__main__":
    if len(sys.argv) < 2 or "DATABASE_URL" not in os.environ:
        sys.exit(__doc__)
    PROGRAMS = Path(sys.argv.pop(1)).resolve()
    unittest.main(verbosity=2)
