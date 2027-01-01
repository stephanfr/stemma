#!/usr/bin/env python3
"""Checks functions, and compiles and runs the tests written for what fails.

    check_test.py STEMMA ADAPTER CLANG INPUTS

INPUTS is how many random inputs the conformance suite tries.
"""

import json
import platform
import re
import resource
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

STEMMA, ADAPTER, CLANG, INPUTS = sys.argv[1:]
CORPUS = Path(__file__).resolve().parents[3] / "tests/cpp/corpus"
SIGTRAP = 5
NATIVE = platform.machine() == "aarch64"


def run(*command, ok=True):
    result = subprocess.run([str(c) for c in command], capture_output=True, text=True)
    if ok and result.returncode:
        sys.exit(f"{command} failed:\n{result.stdout}{result.stderr}")
    return result


def expect(condition, message):
    if not condition:
        sys.exit(f"FAILED: {message}")


def ingest(directory, sources, standard="c++23"):
    """Ingests copies of source files as one project."""
    project = directory / "project"
    project.mkdir(parents=True)
    commands = []
    for name, text in sources.items():
        source = project / name
        source.write_text(text)
        arguments = [CLANG, "--target=aarch64-none-elf", f"-std={standard}", "-Og", "-ffreestanding",
                     "-fextend-variable-liveness=none", "-c", str(source), "-o", "x.o"]
        commands.append({"directory": str(project), "file": str(source), "arguments": arguments})
    config, package = directory / "config.json", directory / "corpus.corepkg"
    database = directory / "commands.json"
    database.write_text(json.dumps(commands))
    roots = [{"name": "corpus", "path": str(project), "revision": "test"}]
    config.write_text(json.dumps({"roots": roots, "compile_commands": str(database)}))
    run(STEMMA, "ingest", "--adapter", ADAPTER, "--config", config, "--out", package)
    return project, config, package


def replayed(test, project):
    """Compiles a test as its head says, and runs it."""
    text = test.read_text()
    flags = [f for line in re.findall(r"^//   (.*)$", text, re.MULTILINE) for f in line.split()]
    binary = test.with_suffix("")
    run(CLANG, *flags, "-w", f"-I{project}", "-c", test, "-o", f"{binary}.o")
    run("g++" if NATIVE else "aarch64-linux-gnu-g++", "-static", f"{binary}.o", "-o", binary,
        "-Wl,--unresolved-symbols=ignore-all")  # one is missing on purpose, and never called
    status = run(*([] if NATIVE else ["qemu-aarch64"]), binary, ok=False).returncode
    traps = "It then ends with a trap." in text
    expect(status == -SIGTRAP or (not traps and status == 0), f"{test}: ended with {status}\n{text}")
    return traps


def verdicts(result):
    return dict(reversed(line.split(maxsplit=1)) for line in result.stdout.splitlines()
                if line.startswith(("proved ", "refuted ", "unknown ", "unsupported ")))


def checksum(scratch):
    """Functions with loops that read a buffer of any length."""
    directory = CORPUS.parent / "contracts"
    project, config, package = ingest(scratch / "checksum",
                                      {"checksum.cpp": (directory / "checksum.cpp").read_text()})
    tests = scratch / "checksum-tests"
    result = run(STEMMA, "check", package, "--all", "--cross-check", "--spec", directory / "checksum.md",
                 "--adapter", ADAPTER, "--config", config, "--replay", tests, ok=False)
    names = ["past_odd", "low_odd", "no_carry"]
    expect(verdicts(result) == {f"{space}::{name}": verdict for name in names
                                for space, verdict in [("broken", "refuted"), ("fixed", "proved")]}, result.stdout)
    expect("What a pointer is used for lies inside of the object" in result.stdout, result.stdout)
    written = sorted(tests.glob("*.cpp"))
    expect(written, "no test was written")
    for test in written:
        replayed(test, project)
    print(f"checksum: {len(names)} broken functions refuted, their twins proved for every length")


def record(scratch):
    """Functions that are given objects, and that change them."""
    directory = CORPUS.parent / "contracts"
    _, _, package = ingest(scratch / "record", {"record.cpp": (directory / "record.cpp").read_text()})
    chapter = directory / "record.md"
    check = [STEMMA, "check", package, "--all", "--cross-check", "--spec"]
    result = run(*check, chapter, ok=False)
    found = verdicts(result)
    names = ["parse", "count"]
    for name in names:
        expect(found.get(f"broken::{name}") == "refuted", f"broken::{name}\n{result.stdout}")
        expect(found.get(f"fixed::{name}") == "proved", f"fixed::{name}\n{result.stdout}")
    # Without the rule for views, nothing says that there is anything to read.
    changed = scratch / "record.md"
    changed.write_text(chapter.read_text().replace("always readable(data_, length_)", "always length_ == length_"))
    result = run(*check, changed, ok=False)
    expect(verdicts(result).get("fixed::parse") == "refuted", result.stdout)
    print(f"record: {len(names)} broken functions refuted, their twins proved for every valid object")


def options(scratch):
    """A list that only a definition by itself describes, and a function without a body."""
    directory = CORPUS.parent / "contracts"
    _, _, package = ingest(scratch / "options", {"options.cpp": (directory / "options.cpp").read_text()})
    chapter = directory / "options.md"
    check = [STEMMA, "check", package, "--all", "--cross-check", "--spec"]
    result = run(*check, chapter, ok=False)
    found = verdicts(result)
    names = ["read", "pick"]
    for name in names:
        expect(found.get(f"broken::{name}") == "refuted", f"broken::{name}\n{result.stdout}")
        expect(found.get(f"fixed::{name}") == "proved", f"fixed::{name}\n{result.stdout}")
    # A proof names what it takes on trust.
    proof = result.stdout.split("fixed::pick\n", 1)[1]
    trusts = proof.startswith("    takes on trust: ") and "every source has to keep below the limit" in proof.split("\n", 1)[0]
    expect(trusts, result.stdout)
    # So does a requirement, and it is met only if all its contracts are.
    trust = "    takes on trust: shared::Source::next, because every source has to keep below the limit\n"
    for wanted in [
        f"Rule 1: proved\n{trust}",
        f"Rule 2: not proved\n    broken::pick is refuted\n{trust}",
        f"Rule 3: assumed, not proved\n{trust}",
        "Rule 4: not proved\n    shared::Source::close has no contract that applies\n",
        "Rule 5: not met because a source does not say what it gave before\n",
        "requirements: 1 proved, 1 assumed, 1 not met on purpose, 2 not proved\n",
    ]:
        expect(wanted in result.stdout, f"{wanted}\n{result.stdout}")
    # Which function a virtual call reaches is not known without its contract.
    text = chapter.read_text()
    begin = text.index("contract shared::Source::next")
    changed = scratch / "options.md"
    changed.write_text(text[:begin] + text[text.index("contract broken::pick"):])
    result = run(*check, changed, ok=False)
    expect(verdicts(result).get("fixed::pick") == "unsupported", result.stdout)
    print(f"options: {len(names)} broken functions refuted, their twins proved, one with an assumption")


def lists(scratch):
    """Loops over short lists inside of objects, and changes of a part of an object."""
    directory = CORPUS.parent / "contracts"
    _, _, package = ingest(scratch / "lists", {"lists.cpp": (directory / "lists.cpp").read_text()})
    result = run(STEMMA, "check", package, "--all", "--cross-check", "--spec", directory / "lists.md", ok=False)
    found = verdicts(result)
    names = ["restart", "choose", "replace", "count", "without", "filled", "read", "rounds", "forget", "clear"]
    for name in names:
        expect(found.get(f"broken::{name}") == "refuted", f"broken::{name}\n{result.stdout}")
        expect(found.get(f"fixed::{name}") == "proved", f"fixed::{name}\n{result.stdout}")
    # The caller of a wrong function is right only on paper.
    expect("broken::open\n    counts only if _ZN6broken7restart" in result.stdout, result.stdout)
    expect(found.get("fixed::open") == "proved", result.stdout)
    expect(found.get("unsupported::remove") == "unsupported", result.stdout)
    print(f"lists: {len(names)} broken functions refuted, their twins proved")


def ring(scratch):
    """An object that two tasks use at the same time, and copies of any length."""
    directory = CORPUS.parent / "contracts"
    _, _, package = ingest(scratch / "ring", {"ring.cpp": (directory / "ring.cpp").read_text()})
    result = run(STEMMA, "check", package, "--all", "--cross-check", "--spec", directory / "ring.md", ok=False)
    found = verdicts(result)
    names = ["put", "fill", "join", "take", "shift", "fit", "first", "name", "Fresh::Fresh", "climb", "lend_names",
             "hand_on"]
    for name in names:
        expect(found.get(f"broken::{name}") == "refuted", f"broken::{name}\n{result.stdout}")
        expect(found.get(f"fixed::{name}") == "proved", f"fixed::{name}\n{result.stdout}")
    expect(found.get("unsupported::local") == "unsupported", result.stdout)
    expect(re.search(r"requires\n +is false for .*memory = constant \[", result.stdout), result.stdout)
    # Without a contract, nothing says which task it is.
    expect("for which the contract has to say which task calls the function" in result.stdout, result.stdout)
    print(f"ring: {len(names)} broken functions refuted, their twins proved whatever the other task does")


def contracts(scratch):
    """Functions against the contracts of a chapter."""
    directory = CORPUS.parent / "contracts"
    _, _, package = ingest(scratch / "contracts", {"sequence.cpp": (directory / "sequence.cpp").read_text()})
    chapter = directory / "sequence.md"
    check = [STEMMA, "check", package, "--all", "--cross-check", "--spec"]
    result = run(*check, chapter, ok=False)
    found = verdicts(result)
    names = ["before", "order", "slot_of"]
    for name in names:
        expect(found.get(f"broken::{name}") == "refuted", f"broken::{name}\n{result.stdout}")
        expect(found.get(f"fixed::{name}") == "proved", f"fixed::{name}\n{result.stdout}")
    for name in ["operator<", "broken::slot", "fixed::slot"]:
        expect(found.get(name) == "proved", f"{name}\n{result.stdout}")
    expect(result.returncode == 1, "broken functions passed")

    # A contract that is wrong itself is never used.
    text = chapter.read_text()
    changed = scratch / "changed.md"
    changed.write_text(text.replace("define opposite(a: uint32, b: uint32) = distance(a, b) == 2^31",
                                    "define opposite(a: uint32, b: uint32) = distance(a, b) == 2^30"))
    result = run(*check, changed, ok=False)
    expect(result.returncode == 1 and "refuted      operator<" in result.stdout, result.stdout)
    changed.write_text(text.replace("  when before(b.value_, a.value_):  returns 1\n  otherwise:  ",
                                    "  when before(b.value_, a.value_):  returns 1\n  when true:  "))
    result = run(*check, changed, ok=False)
    expect(result.returncode == 1 and "apply at once" in result.stdout and "proved  " not in result.stdout,
           result.stdout)
    print(f"contracts: {len(names)} broken functions refuted, their twins proved")


def main(scratch):
    contracts(scratch)
    checksum(scratch)
    record(scratch)
    options(scratch)
    lists(scratch)
    ring(scratch)
    quick(scratch)
    corpus = (CORPUS / "corpus.cpp").read_text()
    project, config, package = ingest(scratch / "corpus", {"corpus.cpp": corpus})

    suite = run(STEMMA, "conformance", "--adapter", ADAPTER, "--config", config, "--cases", CORPUS / "cases",
                "--work", scratch / "work", "--inputs", INPUTS, "--cross-check", ok=False)
    print(suite.stdout, end="")
    expect(suite.returncode == 0, "the conformance suite")

    # Every counterexample is also a C++ program that shows the fault.
    tests = scratch / "tests"
    result = run(STEMMA, "check", package, "broken::", "--adapter", ADAPTER, "--config", config,
                 "--replay", tests, ok=False)
    expect(result.returncode == 1, "broken functions passed")
    expect("test: broken::negate((-2147483647 - 1))" in result.stdout, result.stdout)
    written = sorted(tests.glob("*.cpp"))
    with ThreadPoolExecutor() as pool:
        trapped = sum(pool.map(lambda test: replayed(test, project), written))
    # Compiled code notices no reads of what has no value, no pointers to the wrong place and no overlap.
    # Whatever has a trap must reach it: only a check the compiled code cannot make may be missed.
    silent = [test for test in written if re.search(
        r"fails the check cpp\.(uninitialized-read|out-of-bounds|lifetime|pointer-range|overlapping-copy)\.",
        test.read_text())]
    expect(len(written) > 30 and trapped >= len(written) - len(silent), f"{trapped} of {len(written)} tests trap")
    print(f"{len(written)} tests written in C++: {trapped} trap, as they should")

    # Only a full proof counts as success.
    for function, status in [("fixed::average", 0), ("broken::average", 1), ("unsupported::loop", 1),
                             ("unsupported::through", 1), ("no_such_function", 2)]:
        found = run(STEMMA, "check", package, function, ok=False)
        expect(found.returncode == status, f"{function}: {found.returncode}\n{found.stdout}")
    through = run(STEMMA, "check", package, "unsupported::through", ok=False).stdout
    expect("has cpp.loop" in through, through)

    two_versions(scratch)
    several_files(scratch)
    print("check, replay and diff: passed")


def quick(scratch):
    """Only one function is checked: its proof counts only if what it relies on is proved as well."""
    _, _, package = ingest(scratch / "quick", {"quick.cpp": """
        namespace broken { unsigned half(unsigned a) { return a; } unsigned caller(unsigned a) { return half(a); } }
        namespace fixed { unsigned half(unsigned a) { return a / 2; } unsigned caller(unsigned a) { return half(a); } }
    """})
    chapter = scratch / "quick.md"
    chapter.write_text("```stemma\n" + "".join(
        f"contract {space}::{name}(a: uint32)\n  returns some r where 2 * uint32(r) <= a\n"
        for space in ["broken", "fixed"] for name in ["half", "caller"]) + "```\n")
    check = [STEMMA, "check", package, "--spec", chapter, "--times"]
    for space, status in [("broken", 1), ("fixed", 0)]:
        full = run(*check, f"{space}::caller", ok=False)
        expect(full.returncode == status, f"{space}\n{full.stdout}")
        expect(verdicts(full).get(f"{space}::half") == ("refuted" if status else "proved"), full.stdout)
        only = run(*check, "--only", "--within", "60", f"{space}::caller", ok=False)
        expect(verdicts(only) == {f"{space}::caller": "proved"}, only.stdout)
        expect(f"counts only if these keep their contracts, not checked now: {space}::half\n" in only.stdout, only.stdout)
        expect(re.search(rf"^times:\n +\d+\.\d s  {space}::caller$", only.stdout, re.MULTILINE), only.stdout)
    # The code of a wrong function is no better in a hurry.
    expect(run(*check, "--only", "broken::half", ok=False).returncode == 1, "broken::half passed")
    # One question alone gets the same answer, but proves nothing about the function.
    promise = "The function does what this case says"
    for space, how in [("broken", "is wrong"), ("fixed", "holds")]:
        one = run(*check, "--question", promise, f"{space}::half", ok=False)
        expect(one.returncode == 1, f"{space}\n{one.stdout}")
        expect(verdicts(one) == {f"{space}::half": "refuted" if space == "broken" else "unknown"}, one.stdout)
        expect(re.search(rf"^    {how} after \d+\.\d s: .*{promise}$", one.stdout, re.MULTILINE), one.stdout)
        expect(re.search(r"asked 1 of \d+ questions, so it is not proved", one.stdout), one.stdout)
    # Nor does a text that is in none of them.
    none = run(*check, "--question", "no such thing", "fixed::half", ok=False)
    expect(none.returncode == 1 and verdicts(none) == {"fixed::half": "unknown"}, none.stdout)
    expect("asked 0 of " in none.stdout, none.stdout)
    print("quick: a proof says what was not checked")


def two_versions(scratch):
    old = """
        int same(int a) { return a & 1; }
        int rewritten(unsigned a) { return a % 8; }
        int changed(int a) { return a > 10 ? 10 : a; }
        int more_defined(int a) { return a + 1; }
        int less_defined(unsigned a) { return a != 0; }
        int calls(int a) { return changed(a); }
        int loops(int a) { int s = 0; for (int i = 0; i < 3; ++i) s ^= a; return s; }
        int calls_loop(int a) { return loops(a); }
        int removed() { return 1; }
    """
    new = """
        int same(int a) { return a & 1; }
        int rewritten(unsigned a) { return a & 7; }
        int changed(int a) { return a >= 10 ? 9 : a; }
        int more_defined(int a) { return a == 2147483647 ? a : a + 1; }
        int less_defined(unsigned a) { return a / a; }
        int calls(int a) { return changed(a); }
        int loops(int a) { int s = 0; for (int i = 0; i < 5; ++i) s ^= a; return s; }
        int calls_loop(int a) { return loops(a); }
        int added() { return 1; }
    """
    packages = [ingest(scratch / name, {"a.cpp": text})[2] for name, text in [("old", old), ("new", new)]]
    result = run(STEMMA, "diff", *packages, ok=False)
    expect(result.returncode == 1, "different versions passed")
    for wanted in [r"^equivalent +rewritten$", r"^differs +changed\n    for a = \d+", r"^equivalent +more_defined$",
                   r"^differs +less_defined\n    for a = 0\n    the old one returns 0\n"
                   r"    the new one fails the check cpp.division-by-zero at a.cpp:6:\d+$",
                   r"^differs +calls$", r"^unsupported +loops$", r"^unsupported +calls_loop$", r"^added +added$", r"^removed +removed$",
                   r"^1 unchanged, 2 equivalent, 3 differ, 2 not decided, 1 added, 1 removed$"]:
        expect(re.search(wanted, result.stdout, re.MULTILINE), f"no {wanted} in\n{result.stdout}")
    expect(run(STEMMA, "diff", packages[0], packages[0], "--function", "changed").returncode == 0, "diff with itself")


def several_files(scratch):
    """A call into another file, and an inline function that two files see differently."""
    _, _, package = ingest(scratch / "files", {
        "a.cpp": "int twice(int) noexcept;\n"
                 "int small(bool b) { return twice(b ? 3 : 4); }\n"
                 "int large(int a) { return twice(a); }\n",
        "b.cpp": "int twice(int a) noexcept { return a * 2; }\n",
        "shared.h": "#pragma once\n#ifndef LIMIT\n#define LIMIT 1\n#endif\n"
                    "inline int limit() { return LIMIT; }\ninline int agreed() { return 7; }\n",
        "c.cpp": '#include "shared.h"\nint c() { return limit() + agreed(); }\n',
        "d.cpp": '#define LIMIT 2\n#include "shared.h"\nint d() { return limit(); }\nint e() { return agreed(); }\n',
    })
    for function, status, wanted in [
        ("small", 0, "1 proved"),
        ("large", 1, r"b.cpp:1:\d+, in _Z5twicei: A signed calculation fits"),
        # The linker keeps one of the two, so neither may be taken for the other.
        ("limit", 1, "two files compile it differently"),
        ("d", 1, "a call of _Z5limitv, which has cpp.unsupported"),
        ("agreed", 0, "1 proved"),
        ("e", 0, "1 proved"),
    ]:
        found = run(STEMMA, "check", package, function, ok=False)
        expect(found.returncode == status and re.search(wanted, found.stdout), f"{function}\n{found.stdout}")


# The tests trap on purpose, and QEMU would leave a memory dump of each.
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
with tempfile.TemporaryDirectory() as directory:
    main(Path(directory).resolve())
