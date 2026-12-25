#!/usr/bin/env python3
"""Exports facts about a small file, builds it with them, and runs it.

    facts_test.py STEMMA BUILD CLANG

BUILD is the directory with the C++ adapter's build. Also makes facts, copies
and files wrong on purpose, to see that each is noticed.
"""

import json
import platform
import re
import resource
import shlex
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

STEMMA, BUILD, CLANG = sys.argv[1], Path(sys.argv[2]).resolve(), Path(sys.argv[3])
SOURCES = Path(__file__).resolve().parents[3] / "tests/cpp/facts"
ADAPTER, PLUGIN = BUILD / "stemma-adapter-cpp", BUILD / "cpp-opt/stemma-facts.so"
CHANGE = BUILD / "cpp-opt/change_facts"
FLAGS = ["--target=aarch64-none-elf", "-mcpu=cortex-a53", "-std=c++20", "-O2", "-ffreestanding", "-fno-exceptions"]
SIGTRAP = 5
NATIVE = platform.machine() == "aarch64"
GXX = "g++" if NATIVE else "aarch64-linux-gnu-g++"


def run(*command, ok=True):
    result = subprocess.run([str(c) for c in command], capture_output=True, text=True)
    if ok and result.returncode:
        sys.exit(f"{command} failed:\n{result.stdout}{result.stderr}")
    return result


def expect(condition, message):
    if not condition:
        sys.exit(f"FAILED: {message}")


class Project:
    """A copy of the demo, perhaps with a change."""

    def __init__(self, directory, old="", new=""):
        self.directory = directory
        directory.mkdir()
        self.source = directory / "demo.cpp"
        text = (SOURCES / "demo.cpp").read_text()
        expect(not old or text.count(old) == 1, f"the demo has no single {old!r}")
        self.source.write_text(text.replace(old, new) if old else text)
        arguments = [str(CLANG), *FLAGS, "-c", str(self.source), "-o", "x.o"]
        database, self.config = directory / "commands.json", directory / "config.json"
        database.write_text(json.dumps([{"directory": str(directory), "file": str(self.source),
                                         "arguments": arguments}]))
        self.config.write_text(json.dumps({
            "roots": [{"name": "demo", "path": str(directory), "revision": "test"}],
            "compile_commands": str(database), "release": True}))

    def export(self, facts, adapter=ADAPTER, ok=True):
        return run(STEMMA, "facts", "export", "--adapter", adapter, "--config", self.config,
                   "--out", facts, "--work", self.directory / f"{facts.stem}-work", ok=ok)

    def build(self, name, facts=None, audit=False, ok=True):
        """The object file, and where the reports are."""
        output, reports = self.directory / f"{name}.o", self.directory / f"{name}-reports"
        plugin = [] if facts is None else [
            f"-fplugin={PLUGIN}", f"-fpass-plugin={PLUGIN}", "-mllvm", f"-stemma-facts={facts}",
            "-mllvm", f"-stemma-report={reports}"]
        if audit:
            plugin += ["-mllvm", "-stemma-audit"]
        result = run(CLANG, *FLAGS, *plugin, "-c", self.source, "-o", output, ok=ok)
        return (output, reports) if ok else result


def results(built):
    """What the program prints with this object file, and how it ends."""
    program = built[0].with_suffix("")
    run(GXX, "-std=c++20", "-static", SOURCES / "run.cpp", built[0], "-o", program)
    result = run(*([] if NATIVE else ["qemu-aarch64"]), program, ok=False)
    return result.returncode, result.stdout


def code(built):
    """The instructions of each function, copies included, without addresses."""
    text = run(CLANG.parent / "llvm-objdump", "-dr", "--no-show-raw-insn", built[0]).stdout
    # A target that the linker fills in is on the next line.
    text = re.sub(r"0x[0-9a-f]+ <\S+>\n\s+[0-9a-f]+:\s+R_AARCH64_(?:CALL|JUMP)26\s+(\S+)", r"<\1>", text)
    text = re.sub(r"^ +[0-9a-f]+:\s+|0x[0-9a-f]+ (?=<)|^\s*nop\n", "", text, flags=re.MULTILINE)
    functions = re.split(r"^[0-9a-f]+ <(.*)>:$", text, flags=re.MULTILINE)
    bodies = [re.sub(r"^nop\n", "", body, flags=re.MULTILINE).strip() for body in functions[2::2]]
    return dict(zip(functions[1::2], bodies))


def tests_zero(instructions):
    return re.search(r"\bcbn?z\b|cmp\s+w\d+, #0x0", instructions) is not None


def called(instructions):
    return re.findall(r"^bl?\s+<([^>+]*)>", instructions, re.MULTILINE)


def in_callers(result):
    return set(re.findall(r"^in (\S+)$", result.stdout, re.MULTILINE))


def report(facts, built, ok=True):
    return run(STEMMA, "facts", "report", "--facts", facts, built[1], ok=ok)


def checks_go(scratch):
    project = Project(scratch / "demo")
    facts = scratch / "demo.facts"
    exported = project.export(facts)
    callers = {"_Z6provenii", "_Z9fixed_sumii", "_Z6sharedRK4Pairj", "_Z3ownij", "_Z6roundsij"}
    expect(in_callers(exported) == callers, exported.stdout)
    expect("7 branches decided in 5 functions, with 4 copies" in exported.stdout, exported.stdout)
    expect("1 are not proved safe" in exported.stdout, exported.stdout)
    # `used` can change, `index` cannot.
    shared = exported.stdout.split("in _Z6sharedRK4Pairj\n")[1].split("\nin ")[0]
    expect(shared.count("never") == 1 and "demo.cpp:40:" in shared, exported.stdout)

    with ThreadPoolExecutor() as pool:
        plain, with_facts, audit = pool.map(
            lambda arguments: project.build(*arguments),
            [("plain",), ("facts", facts), ("audit", facts, True)])
        plain_run, facts_run, audit_run = pool.map(results, [plain, with_facts, audit])
    expect(plain_run[0] == 0 and plain_run[1], plain_run)
    expect(facts_run == plain_run, "the results with facts are different")
    expect(audit_run == plain_run, f"the audit build is different: it ended with {audit_run[0]}")

    functions = code(with_facts)
    [copy] = [name for name in functions if name.startswith("_Z4halfii.stemma.")]
    expect(not tests_zero(functions[copy]), functions[copy])
    expect(tests_zero(functions["_Z4halfii"]), functions["_Z4halfii"])
    expect(called(functions["_Z6provenii"]) == [copy], functions["_Z6provenii"])
    expect(called(functions["_Z8unprovenii"]) == ["_Z4halfii"], functions["_Z8unprovenii"])
    expect(called(functions["_Z10broken_sumii"]) == ["_Z4halfii"], functions["_Z10broken_sumii"])
    expect(not any("stemma" in name for name in code(plain)), "copies without facts")

    said = report(facts, with_facts).stdout
    expect(said.split("in _Z", 1)[1].rsplit("\n", 2)[0] ==
           exported.stdout.split("in _Z", 1)[1].rsplit("\n", 2)[0], said)
    expect("audit build" not in said and "audit build" in report(facts, audit).stdout, said)
    print("facts: 7 checks gone, the results are the same, the audit build does not trap")
    return project, facts, plain_run


def edits(scratch, facts):
    """Code that was changed after the proof keeps all checks."""
    cases = [
        # The function that has the check, one that calls it, one in between.
        ("callee", "    return -9;\n", "    return 5;\n",
         {"_Z6provenii", "_Z9fixed_sumii", "_Z6roundsij"}),
        ("caller", "  if (by < 1)\n    return -1;\n  return half(value, by);",
         "  if (by < 0)\n    return -1;\n  return half(value, by);", {"_Z6provenii", "_Z6roundsij"}),
        ("type", "  unsigned used;\n", "  unsigned used, more;\n", {"_Z6sharedRK4Pairj", "_Z3ownij"}),
    ]

    def one(case):
        name, old, new, kept = case
        project = Project(scratch / f"edited-{name}", old, new)
        with_facts, plain = project.build("facts", facts), project.build("plain")
        said = report(facts, with_facts).stdout
        found = set(re.findall(r"^keeps its checks: (\S+):", said, re.MULTILINE))
        expect(found == kept, f"{name}: {said}")
        ours, theirs = code(with_facts), code(plain)
        for function in kept:
            expect(ours[function] == theirs[function], f"{name}: {ours[function]}\n{theirs[function]}")
        if name != "type":  # run.cpp has the old one
            expect(results(with_facts) == results(plain), f"{name}: the results are different")
        # And with new proofs they go again, where that is still right.
        again = scratch / f"edited-{name}.facts"
        return in_callers(project.export(again))

    with ThreadPoolExecutor() as pool:
        callee, caller, _ = pool.map(one, cases)
    expect("_Z6provenii" in callee, callee)
    expect("_Z6provenii" not in caller, caller)
    print("edited: code that is not what was proved keeps its checks")


def adapter_that(scratch, name, script):
    path = scratch / f"adapter-{name}"
    path.write_text(f"#!/usr/bin/env bash\n# Called like the adapter.\nset -euo pipefail\n"
                    f"adapter={shlex.quote(str(ADAPTER))} change={shlex.quote(str(CHANGE))}\n{script}")
    path.chmod(0o755)
    return path


# Finds the two files among the arguments.
FIND = """arguments=("$@")
for i in "${!arguments[@]}"; do
  case "${arguments[$i]}" in
    --facts) wanted=$((i + 1)) ;;
    --facts-out) made=$((i + 1)) ;;
  esac
done
[ -n "${wanted:-}" ] || exec "$adapter" "$@"
"""


def lies(scratch, project, plain):
    # The adapter makes copies that leave out the wrong way, and says that they
    # are what it was asked for.
    wrong_copy = adapter_that(scratch, "wrong-copy", FIND + """
in=${arguments[$wanted]} out=${arguments[$made]}
"$change" lie "$in" "$in.lie"
arguments[$wanted]=$in.lie arguments[$made]=$out.lie
"$adapter" "${arguments[@]}"
"$change" lie "$out.lie" "$out"
""")
    refused = scratch / "refused.facts"
    said = project.export(refused, wrong_copy)
    expect("is not proved equivalent: the way that is left in block" in said.stdout, said.stdout)
    expect("0 branches decided in 0 functions" in said.stdout, said.stdout)
    built = project.build("refused", refused)
    expect(not any("stemma" in name for name in code(built)), "a wrong copy was used")

    # Or it says what it did.
    other_facts = adapter_that(scratch, "other-facts", FIND + """
in=${arguments[$wanted]}
"$change" lie "$in" "$in.lie"
arguments[$wanted]=$in.lie
exec "$adapter" "${arguments[@]}"
""")
    said = project.export(scratch / "other.facts", other_facts, ok=False)
    expect(said.returncode and "other facts than it was asked about" in said.stderr, said.stdout + said.stderr)
    expect(not (scratch / "other.facts").exists(), "facts that were refused were written")

    # A false fact that got past every proof. The build does what it says, and
    # only the audit build notices.
    wanted, false = scratch / "false.wanted", scratch / "false.facts"
    run(CHANGE, "lie", project.directory / "demo-work/wanted.facts", wanted)
    run(ADAPTER, "ingest", "--config", project.config, "--out", scratch / "false.corepkg",
        "--facts", wanted, "--facts-out", false)
    with ThreadPoolExecutor() as pool:
        with_facts, audit = pool.map(lambda a: results(project.build(*a)),
                                     [("false", false), ("false-audit", false, True)])
    expect(with_facts[1] != plain[1], "the lie makes no difference, so this tests nothing")
    expect(audit[0] in (-SIGTRAP, 128 + SIGTRAP), f"the audit build ended with {audit[0]}")
    print("lies: a wrong copy is refused, and a false fact makes the audit build trap")


def bad_files(scratch, project, facts):
    content = facts.read_bytes()
    cases = {"missing": None, "empty": b"", "cut": content[:len(content) // 2], "text": b"no facts\n"}
    for name, data in cases.items():
        path = scratch / f"bad-{name}.facts"
        if data is not None:
            path.write_bytes(data)
        result = project.build(f"bad-{name}", path, ok=False)
        expect(result.returncode and "not a facts file" in result.stderr, f"{name}: {result.stderr}")

    # Changed after the proof: then it is not the copy that was proved.
    changed = scratch / "changed.facts"
    run(CHANGE, "lie", facts, changed)
    built = project.build("changed", changed)
    said = report(changed, built).stdout
    expect(said.count("a copy came out differently") == 5, said)
    expect(not any("stemma" in name for name in code(built)), "a copy that was not proved was used")
    other = report(facts, built, ok=False)
    expect(other.returncode and "made with other facts" in other.stderr, other.stderr)
    print("files: broken ones stop the build, changed ones are not used")


# Some programs trap on purpose.
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
with tempfile.TemporaryDirectory() as scratch:
    scratch = Path(scratch)
    project, facts, plain = checks_go(scratch)
    edits(scratch, facts)
    lies(scratch, project, plain)
    bad_files(scratch, project, facts)
