// The pages of the application. The address after # says which one is open.
// Opening a page only reads; whatever changes something has a button.

import { at, get, post, signedIn, signIn, signOut } from "./server.js";
import {
  badge, beside, block, button, el, mark, rich, say, standing, whole, written,
} from "./parts.js";

const ROLES = ["viewer", "author", "approver", "admin"];
const main = document.getElementById("main");

/** What is known about the user, and what has been chosen in this tab. */
let me = null;
/** New revisions of code for the next commit, by workspace and branch. */
const chosen = {};
/** The items of the last commit, offered for review. */
let fresh = [];

// Going from page to page

let turn = 0;
let timers = [];
/** Asks before unsaved text is lost. */
let dirty = false;
let here = location.hash;
/** The address whose item has been scrolled to. */
let scrolled = null;

const later = (work, wait) => timers.push(setTimeout(work, wait));
const go = (address) => {
  if (location.hash === address) open();
  else location.hash = address;
};
const link = (address, ...label) => el("a", { href: address }, label);

window.addEventListener("hashchange", () => {
  if (location.hash === here) return;
  if (dirty && !confirm("You have changes that are not kept as a draft. Leave them?")) {
    history.replaceState(null, "", here);
    return;
  }
  open();
});
window.addEventListener("beforeunload", (event) => {
  if (dirty) event.preventDefault();
});

async function open() {
  const mine = ++turn;
  here = location.hash;
  dirty = false;
  timers.forEach(clearTimeout);
  timers = [];
  try {
    const nodes = await page(() => mine === turn);
    if (mine !== turn) return;
    main.replaceChildren(...[nodes].flat(Infinity).filter(Boolean));
  } catch (error) {
    if (mine !== turn) return;
    if (error.status === 401) {
      me = null;
      top();
      main.replaceChildren(signInPage());
      return;
    }
    main.replaceChildren(el("p.warning", error.message), link("#/", "All workspaces"));
  }
  // Tells tests, and whoever looks, which address the page belongs to.
  main.dataset.open = here;
  main.focus({ preventScroll: true });
}

async function page(current) {
  main.className = "";
  if (!signedIn()) {
    me = null;
    top();
    return signInPage();
  }
  me ??= await get("/workspaces");
  const parts = location.hash.replace(/^#\/?/, "").split("/").filter(Boolean).map(decodeURIComponent);
  const [, w, b = "main", view = "contents", ...rest] = parts;
  if (parts[0] !== "w" || !w) {
    top();
    return workspacesPage();
  }
  const role = me.workspaces.find((one) => one.name === w)?.role;
  const branch = new Branch(w, b, role, current);
  top(branch, view);
  const pages = {
    contents: contentsPage, requirements: requirementsPage, read: readPage, edit: editPage, drafts: draftsPage,
    reviews: rest.length ? reviewPage : reviewsPage, ask: askPage,
    lapsed: lapsedPage, merge: mergePage, code: codePage,
  };
  if (!Object.hasOwn(pages, view)) throw new Error("There is no such page.");
  document.title = `${rest[0] ?? view} · ${w} · Stemma`;
  return pages[view](branch, ...rest);
}

class Branch {
  constructor(workspace, name, role, current) {
    Object.assign(this, { workspace, name, role, current });
    this.api = at`/workspaces/${workspace}/branches/${name}`;
    this.all = at`/workspaces/${workspace}`;
  }
  may(role) { return ROLES.indexOf(this.role) >= ROLES.indexOf(role); }
  to(view, ...rest) {
    return "#/" + ["w", this.workspace, this.name, view, ...rest].map(encodeURIComponent).join("/");
  }
  get key() { return `${this.workspace}/${this.name}`; }
  get code() { return chosen[this.key] ?? {}; }
}

function top(branch, view) {
  const bar = document.getElementById("top");
  if (!me) return bar.replaceChildren();
  const tab = (name, label) =>
    el("a", { href: branch.to(name), "aria-current": view === name ? "page" : null }, label);
  bar.replaceChildren(el("nav", { "aria-label": "Pages" },
    link("#/", "Stemma"),
    branch && [
      el("span", `${branch.workspace} / ${branch.name}`),
      tab("contents", "Chapters"), tab("requirements", "Requirements"),
      branch.may("author") && tab("drafts", "My drafts"),
      tab("reviews", "Reviews"), tab("lapsed", "Lapsed approvals"),
      tab("merge", "Branches"), tab("code", "Code"),
    ],
    el("span.end", el("span", me.user, branch?.role && ` (${branch.role})`),
      button("Sign out", async () => {
        await signOut().catch(() => {});
        me = null;
        go("#/");
        open();
      }))));
}

function signInPage() {
  const email = el("input", { type: "email", autocomplete: "username", required: true });
  const password = el("input", { type: "password", autocomplete: "current-password", required: true });
  const submit = async (event) => {
    event.preventDefault();
    try {
      await signIn(email.value, password.value);
      open();
    } catch (error) {
      password.value = "";
      say(error);
    }
  };
  return el("form.sign-in", { onsubmit: submit }, el("h1", "Sign in to Stemma"),
    el("label", "Email address", email), el("label", "Password", password),
    el("button.main", { type: "submit" }, "Sign in"));
}

function workspacesPage() {
  document.title = "Stemma";
  return [el("h1", "Your workspaces"),
    me.workspaces.length === 0 && el("p", "You are not a member of any workspace yet."),
    el("ul.plain", me.workspaces.map((w) => el("li",
      link(`#/w/${encodeURIComponent(w.name)}/main`, w.name), el("span.soft", w.role))))];
}

// Reading

const warnings = (all) => all.map((text) => el("p.warning", text));

/** The notices about these items, for those who may write. */
async function notices(branch) {
  return branch.may("author") ? get(`${branch.api}/notices`) : [];
}

const notice = (n) => el("p.notice",
  `${n.by} has a draft of ${n.kind === "chapter" ? "the structure of this chapter" : n.name}, `
  + `last changed on ${n.at} UTC. You will see it once it is committed.`);

async function contentsPage(branch) {
  const [state, others] = await Promise.all([post(`${branch.api}/look`), notices(branch)]);
  const row = (item) => el("li", link(branch.to("read", item.chapter, item.item), item.name),
    others.some((n) => n.item === item.item) && el("small", "someone has a draft of it"),
    standing(item));
  const name = el("input", { placeholder: "name-of-the-chapter", "aria-label": "Name of the new chapter" });
  const create = () => {
    if (!/^[A-Za-z0-9][A-Za-z0-9._-]*$/.test(name.value))
      throw new Error("Use letters, digits, “-”, “_” and “.” for the name.");
    go(branch.to("edit", name.value));
  };
  return [el("h1", "Chapters"), warnings(state.warnings),
    el("p.soft", "Code: ", Object.entries(state.code)
      .map(([repo, revision]) => `${repo} at ${revision.slice(0, 12)}`).join(", ") || "none"),
    state.chapters.length === 0 && el("p", "There are no chapters yet."),
    state.chapters.map((c) => [
      el("h2", link(branch.to("read", c.name), c.title)),
      el("ul.plain", state.items.filter((i) => i.chapter === c.name).map(row))]),
    branch.may("author") && el("div.row", name, button("New chapter", create),
      button("Check all contracts", async () => {
        const { queued } = await post(`${branch.api}/prove`, { again: true });
        say(queued ? `${queued} proofs are waiting for a worker.` : "Everything is checked already.");
        open();
      }))];
}

/** Which requirements are proved, and what every proof takes on trust. */
async function requirementsPage(branch) {
  const [state, status] = await Promise.all(
    [post(`${branch.api}/look`), get(`${branch.api}/status`)]);
  const known = new Map(status.items.map((i) => [i.item, i]));
  const all = state.items.filter((i) => i.kind === "requirement");
  if (all.some((i) => i.verdict === "waiting")) later(open, 3000);
  const trusts = (i) => known.get(i.item)?.trusted ?? [];
  const row = (i) => el("li", link(branch.to("read", i.chapter, i.item), i.name), standing(i),
    el("div.why", (known.get(i.item)?.lines ?? []).map((line) => el("p.soft", line))));
  const group = (title, verdicts) => {
    const some = all.filter((i) => verdicts === null
      ? !["proved", "assumed", "unmet"].includes(i.verdict) : verdicts.includes(i.verdict));
    return some.length > 0 && [el("h2", `${title} (${some.length})`),
      el("ul.plain", { "data-group": title }, some.map(row))];
  };
  const taken = [...new Set(state.items.flatMap(trusts))].sort();
  const resting = (one) => state.items.filter((i) => trusts(i).includes(one));
  return [el("h1", "Requirements"), warnings(state.warnings),
    all.length === 0 && el("p", "No chapter names a requirement yet."),
    group("Not proved", null), group("Not met, on purpose", ["unmet"]),
    group("Assumed", ["assumed"]), group("Proved", ["proved"]),
    el("h2", `Taken on trust (${taken.length})`),
    taken.length === 0 ? el("p", "No proof here rests on an assumption.")
      : el("ul.plain", { "data-group": "Taken on trust" }, taken.map((one) => el("li", one,
        el("details", el("summary", `${resting(one).length} items rest on this`),
          el("ul", resting(one).map((i) => el("li", link(branch.to("read", i.chapter, i.item), i.name)))))))) ];
}

/** Approve or withdraw, for one item exactly as it is shown. */
function decide(branch, item, done) {
  if (!branch.may("approver") || item.approval === null || item.gone) return null;
  const place = el("span.row");
  const ask = button("Approve…", () => {
    const yes = button(`Yes, approve as ${me.user}`, async () => {
      await post(`${branch.api}/approve`, { items: { [item.item]: item.closure } });
      say(`You approved ${item.name}.`);
      done();
    }, { kind: "main" });
    const uses = item.kind === "requirement" ? "contracts it names" : "definitions it uses";
    place.replaceChildren(el("span", `Approve exactly this text, with the ${uses}?`),
      yes, button("Cancel", () => place.replaceChildren(ask)));
    yes.focus();
  });
  const withdraw = button("Withdraw my approval", async () => {
    await post(`${branch.all}/withdraw`, { item: item.item });
    say(`You withdrew your approval of ${item.name}.`);
    done();
  });
  place.append(item.mine ? withdraw : ask);
  return place;
}

/** A chapter for reading. `extra` gives what stands above an item. */
function chapterParts(state, extra) {
  return state.parts.map((part) => part.blocks
    ? part.blocks.map((b) => block(b, extra(b)))
    : rich("div.prose", part.html));
}

const waiting = (state) => (state.parts ?? []).flatMap((p) => p.blocks ?? [])
  .concat(state.blocks ?? []).some((b) => b.verdict === "waiting");

async function readPage(branch, chapter, item) {
  const [state, others] = await Promise.all(
    [post(`${branch.api}/look`, { chapter }), notices(branch)]);
  const about = (b) => others.filter((n) => n.item === b.item).map(notice);
  const again = async () => {
    const y = scrollY;
    await open();
    scrollTo(0, y);
  };
  if (waiting(state)) later(again, 3000);
  // Only on arriving, not each time the page is brought up to date.
  if (item && scrolled !== here) later(() => document.getElementById(item)?.scrollIntoView(), 0);
  scrolled = here;
  return [
    el("div.row", el("span.soft", `Commit ${state.commit.slice(0, 12)}`),
      branch.may("author") && link(branch.to("edit", chapter), "Edit this chapter")),
    warnings(state.warnings),
    others.filter((n) => n.kind === "chapter" && n.name === chapter).map(notice),
    chapterParts(state, (b) => [
      el("div.head", el("strong", b.name), standing(b), decide(branch, b, again)), about(b)]),
  ];
}

// Writing

const EXAMPLE = (chapter) => `# ${chapter}\n\nWhat this chapter is about.\n\n\`\`\`stemma\n\`\`\`\n`;

async function editPage(branch, chapter) {
  main.className = "broad";
  if (!branch.may("author")) throw new Error("Only authors can write.");
  const head = await get(`${branch.api}/chapters`);
  let old;
  try {
    old = await get(`${branch.api}/chapters/${encodeURIComponent(chapter)}?from=${head.commit}`);
  } catch (error) {
    if (error.now) return stale(branch);
    if (error.status !== 404) throw error;
    old = { commit: head.commit, text: "" };
  }
  const text = el("textarea", { rows: 32, spellcheck: false, "aria-label": "Text of the chapter" });
  text.value = old.text || EXAMPLE(chapter);
  const problem = el("p.warning", { role: "alert" });
  const others = el("div");
  const shown = el("div", { "aria-label": "Preview" });
  const state = el("span.soft");
  let kept = old.text;
  let asked = 0;

  const note = () => {
    dirty = text.value !== kept;
    state.textContent = dirty ? "Not kept yet" : "Kept as your draft, which only you see";
  };
  const show = (answer) => {
    problem.textContent = "";
    shown.replaceChildren(...warnings(answer.warnings),
      ...chapterParts(answer, (b) => el("div.head", el("strong", b.name), standing(b))).flat());
  };
  const preview = async () => {
    const turn = ++asked;
    try {
      const answer = await post(`${branch.api}/look`, { chapter, text: text.value, code: branch.code });
      if (turn === asked && branch.current()) show(answer);
    } catch (error) {
      // The last good preview stays, so that nothing jumps while typing.
      if (turn === asked && branch.current()) problem.textContent = error.message;
    }
  };
  const keep = async () => {
    const sent = text.value;
    await post(`${branch.api}/chapters/${encodeURIComponent(chapter)}`, { from: old.commit, text: sent });
    kept = sent;
    note();
  };
  const follow = async (turn) => {
    const answer = await post(`${branch.api}/look`, { chapter, drafts: true, code: branch.code });
    // Typing starts a preview of its own, and that one counts.
    if (turn !== asked || !branch.current()) return;
    show(answer);
    if (waiting(answer)) later(() => follow(turn).catch(say), 1500);
    else say("Checked. The results are beside the text.");
  };
  const check = async () => {
    clearTimeout(pause);
    await keep();
    const turn = ++asked;
    await post(`${branch.api}/prove`, { chapter, drafts: true, again: true, code: branch.code });
    await follow(turn);
  };
  const watch = async () => {
    const all = await notices(branch).catch(() => []);
    if (!branch.current()) return;
    const known = new Set([...shown.querySelectorAll("section.formal")].map((s) => s.id));
    const about = all.filter((n) => known.has(n.item) || (n.kind === "chapter" && n.name === chapter));
    others.replaceChildren(...about.map(notice));
    later(watch, 15000);
  };
  let pause;
  text.addEventListener("input", () => {
    note();
    // An answer that is still on its way is about an older text.
    asked++;
    clearTimeout(pause);
    pause = setTimeout(preview, 400);
    timers.push(pause);
  });
  note();
  if (!old.text) state.textContent = "New chapter";
  await preview();
  await watch();
  return [el("h1", chapter), others, el("div.editor",
    el("div.write", text, problem, el("div.row",
      button("Check", check, { kind: "main", title: "Keeps the draft and asks for its proofs" }),
      button("Keep draft", async () => {
        await keep();
        say("Kept. Only you see it until you commit.");
      }),
      button("Review and commit…", async () => {
        if (dirty) await keep();
        go(branch.to("drafts"));
      }), state)),
    shown)];
}

/** Drafts that others have overtaken: side by side, with a choice for each. */
async function stale(branch) {
  let conflicts = [];
  try {
    await post(`${branch.api}/update`, { choices: {} });
    say("Others have committed. Your drafts are based on their work now.");
    return pagesAgain();
  } catch (error) {
    if (!error.conflicts) throw error;
    conflicts = error.conflicts;
  }
  main.className = "broad";
  const choices = {};
  const send = button("Use these choices", async () => {
    await post(`${branch.api}/update`, { choices });
    say("Your drafts are based on the newest commit now.");
    open();
  }, { kind: "main" });
  return [el("h1", "Someone else changed the same items"),
    el("p", "Nothing is lost yet. Choose for each item. You can still edit your drafts afterwards."),
    conflictList(conflicts, choices, send, "Your draft", "Committed by others"),
    el("div.row", send)];
}

const pagesAgain = () => {
  setTimeout(open);
  return el("p", "One moment…");
};

/** Conflicts side by side. `send` works once there is a choice for each. */
function conflictList(conflicts, choices, send, ours, theirs) {
  send.disabled = conflicts.length > 0;
  return conflicts.map((c) => {
    const pick = (side, label) => el("label.inline",
      el("input", { type: "radio", name: c.item, value: side, onchange: () => {
        choices[c.item] = side;
        send.disabled = conflicts.some((o) => !choices[o.item]);
      } }), label);
    return el("section.card", { "data-name": c.name }, el("h3", c.name),
      beside(ours, theirs, written(c.ours), written(c.theirs)),
      el("details", el("summary", "What both started from"),
        el("pre.spec", written(c.base) ?? "(it did not exist)")),
      el("fieldset", el("legend", "Which one counts?"),
        pick("ours", ours), pick("theirs", theirs)));
  });
}

async function draftsPage(branch) {
  main.className = "broad";
  if (!branch.may("author")) throw new Error("Only authors have drafts.");
  let state;
  try {
    state = await post(`${branch.api}/look`, { drafts: true, code: branch.code });
  } catch (error) {
    if (error.now) return stale(branch);
    if (error.status !== 400) throw error;
    // The drafts do not fit together. They can still be seen and discarded.
    state = { commit: null, items: [], warnings: [error.message] };
  }
  const [drafts, others] = await Promise.all([get(`${branch.api}/drafts`), notices(branch)]);
  const code = Object.entries(branch.code);
  const summary = (id) => state.items.find((i) => i.item === id);
  if (state.items.some((i) => i.verdict === "waiting")) later(open, 3000);
  const card = (d) => {
    const item = summary(d.item);
    return el("section.card", { "data-name": d.name },
      el("div.row", el("h3", d.name), item && standing(item),
        button("Discard", async () => {
          if (!confirm(`Throw away your draft of ${d.name}?`)) return;
          await post(`${branch.api}/discard`, { item: d.item });
          open();
        })),
      others.filter((n) => n.item === d.item).map(notice),
      beside("Committed", "Your draft", written(d.old), written(d.new)));
  };
  const message = el("input", { "aria-label": "What this commit does", placeholder: "What this commit does", size: 50 });
  const commit = async () => {
    await post(`${branch.api}/commit`, { from: state.commit, message: message.value, code: branch.code });
    delete chosen[branch.key];
    fresh = drafts.filter((d) => d.new && ["definition", "contract", "type_invariant", "requirement"].includes(d.kind))
      .map((d) => d.item);
    say("Committed. Everyone in the workspace sees it now.");
    go(fresh.length ? branch.to("ask") : branch.to("contents"));
  };
  const nothing = drafts.length === 0 && code.length === 0;
  return [el("h1", "My drafts"),
    nothing && el("p", "You have no drafts on this branch."),
    code.map(([repo, revision]) => el("p.notice", `The commit moves ${repo} to ${revision.slice(0, 12)}. `,
      button("Leave the code as it is", () => {
        delete chosen[branch.key];
        open();
      }))),
    warnings(state.warnings),
    drafts.map(card),
    !nothing && state.commit && el("div.row", message, button("Commit", commit, { kind: "main" }),
      button("Check", async () => {
        const { queued } = await post(`${branch.api}/prove`, { drafts: true, again: true, code: branch.code });
        say(queued ? `${queued} proofs are waiting for a worker.` : "Everything is checked already.");
        open();
      }))];
}

// Reviews

async function askPage(branch) {
  const [state, members] = await Promise.all(
    [post(`${branch.api}/look`), get(`${branch.all}/members`)]);
  const able = members.filter((m) => ["approver", "admin"].includes(m.role) && m.email !== me.email);
  const items = state.items.filter((i) => i.approval !== null);
  const box = (value, label, checked) => {
    const input = el("input", { type: "checkbox", value, checked });
    return [input, el("label.inline", input, label)];
  };
  const wanted = items.map((i) => box(i.item, [i.name, " ", standing(i)], fresh.includes(i.item)));
  const people = able.map((m) => box(m.email, `${m.name} (${m.email})`, false));
  const message = el("textarea", { rows: 3 });
  const picked = (all) => all.filter(([input]) => input.checked).map(([input]) => input.value);
  const send = button("Ask for a review", async () => {
    const closures = Object.fromEntries(items.map((i) => [i.item, i.closure]));
    const about = Object.fromEntries(picked(wanted).map((id) => [id, closures[id]]));
    const { review } = await post(`${branch.api}/reviews`,
      { message: message.value, items: about, people: picked(people) });
    fresh = [];
    say("Asked.");
    go(branch.to("reviews", review));
  }, { kind: "main" });
  return [el("h1", "Ask for a review"),
    el("fieldset", el("legend", "What to look at"), wanted.map(([, label]) => label)),
    el("fieldset", el("legend", "Who"), people.map(([, label]) => label),
      people.length === 0 && el("p.soft", "Nobody else in this workspace may approve.")),
    el("label", "Message", message), el("div.row", send)];
}

const settled = (item) => item.approvals.some((a) => !a.own);

function reviewHead(r) {
  const done = r.items.filter(settled).length;
  return [el("p", `Asked by ${r.by} on ${r.at} UTC, of ${r.people.map((p) => p.name).join(", ")}.`),
    r.message && el("p", r.message),
    el("p", badge(done === r.items.length ? "good" : "doubt", `${done} of ${r.items.length} approved`), " ",
      r.closed && `Closed by ${r.closed.by} on ${r.closed.at} UTC.`)];
}

async function reviewsPage(branch) {
  const all = await get(`${branch.api}/reviews`);
  const card = (r) => el("section.card",
    el("h3", link(branch.to("reviews", r.review), r.items.map((i) => i.name).join(", "))),
    r.people.some((p) => p.email === me.email) && !r.closed && el("p.notice", "You have been asked."),
    reviewHead(r));
  const list = (closed) => all.filter((r) => Boolean(r.closed) === closed).map(card);
  return [el("h1", "Reviews"),
    branch.may("author") && el("p", link(branch.to("ask"), "Ask for a review")),
    list(false).length ? list(false) : el("p", "There are no open requests."),
    list(true).length > 0 && el("details", el("summary", "Closed"), list(true))];
}

/** Who has approved what: one row for each item, one column for each person. */
function approvalTable(r) {
  const people = new Map(r.people.map((p) => [p.email, p.name]));
  r.items.forEach((i) => i.approvals.forEach((a) => people.set(a.email, a.by)));
  const cell = (i, email) => {
    const given = i.approvals.find((a) => a.email === email);
    return el("td", given ? [badge(given.own ? "doubt" : "good", "approved"), " ",
      el("small", `${given.at} UTC${given.own ? ", also wrote a part of it" : ""}`)] : el("span.soft", "not yet"));
  };
  return el("div.wide", el("table.approvals",
    el("thead", el("tr", el("th", ""), [...people.values()].map((name) => el("th", name)))),
    el("tbody", r.items.map((i) => el("tr", el("th", i.name),
      [...people.keys()].map((email) => cell(i, email)))))));
}

async function reviewPage(branch, id) {
  const r = (await get(`${branch.api}/reviews`)).find((one) => one.review === id);
  if (!r) throw new Error("There is no such request on this branch.");
  const state = await post(`${branch.api}/look`, { items: r.items.map((i) => i.item) });
  if (waiting(state)) later(open, 3000);
  const blocks = new Map(state.blocks.map((b) => [b.item, b]));
  const one = (i) => {
    const b = blocks.get(i.item);
    // The page has to show what the request is about, or say that it does not.
    if (b && !b.gone && b.closure === i.closure)
      return block(b, el("div.head", el("strong", b.name), standing(b), decide(branch, b, open)));
    return el("section.card", { "data-name": i.name }, el("h3", i.name),
      el("p.warning", i.now ? "This has changed since the request, so approving the request’s text would no longer help. Ask again for the new one."
        : "This is no longer on the branch."),
      beside("What the request is about", "Now", whole(i.then), whole(i.now)));
  };
  const close = me.email === r.email || branch.role === "admin";
  return [el("h1", "Review"), reviewHead(r), approvalTable(r), r.items.map(one),
    close && !r.closed && el("div.row", button("Close this request", async () => {
      await post(at`/workspaces/${branch.workspace}/reviews/${id}/close`);
      open();
    }))];
}

async function lapsedPage(branch) {
  main.className = "broad";
  const all = await get(`${branch.api}/lapsed`);
  const one = (l) => el("section.card", { "data-name": l.name }, el("div.row", el("h3", l.name),
    decide(branch, { ...l, approval: "lapsed", mine: false }, open)),
    el("p", `Approved by ${l.by} on ${l.at} UTC. It, or a definition it uses, has changed since.`),
    l.then ? beside("Approved", "Now", whole(l.then), whole(l.now))
      : [el("p.soft", "The approved text was never on this branch."), el("pre.spec", whole(l.now))]);
  return [el("h1", "Lapsed approvals"),
    all.length === 0 && el("p", "Every approval still counts."), all.map(one)];
}

// Branches and code

async function mergePage(branch, source) {
  main.className = "broad";
  const branches = await get(`${branch.all}/branches`);
  const name = el("input", { "aria-label": "Name of the new branch", placeholder: "new-branch" });
  const other = branches.filter((b) => b.name !== branch.name);
  const list = [el("h1", "Branches"),
    el("ul.plain", other.map((b) => el("li",
      link(`#/w/${encodeURIComponent(branch.workspace)}/${encodeURIComponent(b.name)}`, b.name),
      link(branch.to("merge", b.name), `See what it would bring to ${branch.name}`)))),
    other.length === 0 && el("p", `There is only ${branch.name}.`),
    branch.may("author") && el("div.row", name, button("New branch", async () => {
      await post(`${branch.all}/branches`, { name: name.value, from: branch.name });
      go(`#/w/${encodeURIComponent(branch.workspace)}/${encodeURIComponent(name.value)}`);
    }))];
  if (!source) return list;

  const from = branches.find((b) => b.name === source);
  if (!from) throw new Error(`There is no branch ${source}.`);
  // The commit and not the name, so that only what is shown here gets merged.
  const plan = await get(`${branch.api}/incoming?source=${from.commit}`);
  const message = el("input", { "aria-label": "What this merge does", size: 50, value: `Merge ${source}` });
  const choices = {};
  const send = button(`Merge into ${branch.name}`, async () => {
    await post(`${branch.api}/merge`,
      { from: plan.commit, source: from.commit, message: message.value, choices });
    say("Merged.");
    go(branch.to("contents"));
  }, { kind: "main" });
  return [el("h1", `Merge ${source} into ${branch.name}`),
    Object.entries(plan.code).map(([repo, revision]) =>
      el("p", `${repo} moves to ${revision.slice(0, 12)}.`)),
    plan.conflicts.length > 0 && [el("h2", "Changed on both sides"),
      conflictList(plan.conflicts, choices, send, branch.name, source)],
    el("h2", "Changes"),
    plan.changes.length === 0 && el("p", "Nothing else changes."),
    plan.changes.map((c) => el("section.card", { "data-name": c.name }, el("h3", c.name),
      beside(`${branch.name} now`, "After the merge", written(c.old), written(c.new)))),
    branch.may("author") && el("div.row", message, send)];
}

const OUTCOMES = {
  moved: ["doubt", "moved: the same code under another name"],
  changed: ["doubt", "changed: probably the same function, with other code"],
  orphaned: ["bad", "gone: nothing in the new code fits"],
};

async function codePage(branch, repo, revision) {
  main.className = "broad";
  const [state, revisions] = await Promise.all(
    [post(`${branch.api}/look`), get(`${branch.all}/revisions`)]);
  if (!repo) {
    return [el("h1", "Code"),
      el("p", "Which revision of the code the contracts are about. ",
        "New ones arrive with `stemma ingest --send`."),
      revisions.length === 0 && el("p", "No code has been sent yet."),
      el("ul.plain", revisions.map((r) => el("li", `${r.repo} `, el("code", r.revision.slice(0, 12)),
        el("small", `sent on ${r.at} UTC`),
        state.code[r.repo] === r.revision ? badge("good", "in use")
          : link(branch.to("code", r.repo, r.revision), "See what it would change"))))];
  }
  const found = await post(`${branch.api}/anchors`, { repo, revision });
  const card = (m) => el("section.card", { "data-name": m.name ?? "" },
    el("div.row", el("h3", m.name ?? m.before.signature), badge(...OUTCOMES[m.outcome])),
    m.problem && mark({ tone: "bad", label: "It does not fit the new code", lines: [m.problem] }),
    el("p.soft", `${m.before.place} → ${m.after?.place ?? "nothing"}`),
    m.before.source || m.after?.source
      ? beside("In use now", "New revision", m.before.source?.text, m.after?.source?.text)
      : beside("In use now", "New revision", m.before.signature, m.after?.signature),
    m.renamed && branch.may("author") && [
      el("h4", "The same item for the new name"), beside("Now", "Then", m.text, m.renamed),
      el("div.row", button("It is the same: use this in my draft", async () => {
        await post(`${branch.api}/items/${m.item}`, { from: found.commit, text: m.renamed });
        say("It is in your drafts. An approval has to be given again.");
        open();
      }))]);
  return [el("h1", `${repo} at ${revision.slice(0, 12)}`),
    found.items.length === 0
      ? el("p", "The code of every contract is the same there.")
      : el("p", "The code of these items is not the same there:"),
    found.items.map(card),
    branch.may("author") && el("div.row", button("Use this revision for my next commit", () => {
      chosen[branch.key] = { ...branch.code, [repo]: revision };
      go(branch.to("drafts"));
    }, { kind: "main" }))];
}

open();
