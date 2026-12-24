#!/usr/bin/env python3
"""Runs the adapter through the stemma command on a small project.

    ingest_test.py STEMMA ADAPTER CLANG
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

STEMMA, ADAPTER, CLANG = sys.argv[1:]
CASES = Path(__file__).resolve().parents[3] / "tests/cpp/ingest"


def run(*command, ok=True, **options):
    result = subprocess.run([str(c) for c in command], capture_output=True, text=True, **options)
    if ok and result.returncode:
        sys.exit(f"{command} failed:\n{result.stdout}{result.stderr}")
    return result


def configure(project, config):
    source = str(project / "demo.cpp")
    command = [CLANG, "--target=aarch64-none-elf", "-std=c++20", "-Og", "-ffreestanding", "-c", source, "-o", "x.o"]
    database = config.with_suffix(".commands.json")
    database.write_text(json.dumps([{"directory": str(project), "file": source, "arguments": command}]))
    roots = [{"name": "demo", "path": str(project), "revision": "test"}]
    config.write_text(json.dumps({"roots": roots, "compile_commands": str(database)}))


def ingest(directory, case, ok=True):
    project = directory / "project"
    project.mkdir(parents=True)
    shutil.copy(CASES / case, project / "demo.cpp")
    configure(project, directory / "config.json")
    package, listing = directory / "demo.corepkg", directory / "demo.listing"
    result = run(STEMMA, "ingest", "--adapter", ADAPTER, "--config", directory / "config.json",
                 "--out", package, "--listing", listing, ok=ok)
    return package, listing, result


def expect(condition, message):
    if not condition:
        sys.exit(f"FAILED: {message}")


def main(scratch):
    description = json.loads(run(ADAPTER, "describe").stdout)
    expect(description["language"] == "c++" and description["core_format"] == 0, "describe")

    # A file that does not compile gives no package at all, and an error.
    package, _, result = ingest(scratch / "broken", "broken.cpp", ok=False)
    expect(result.returncode != 0 and not package.exists(), "a broken file gave a package")
    expect("undeclared identifier 'missing'" in result.stderr, "the compiler error is not shown")

    # The same input gives the same files, whatever the directory.
    package, listing, _ = ingest(scratch / "one", "before.cpp")
    other_package, other_listing, _ = ingest(scratch / "another/place", "before.cpp")
    expect(package.read_bytes() == other_package.read_bytes(), "packages depend on the directory")
    expect(listing.read_bytes() == other_listing.read_bytes(), "listings depend on the directory")

    text = run(STEMMA, "package", "print", package).stdout
    for wanted in [
        r'record \S+ "demo::Pair" size 8 align 4 \{\n  first: bv32 offset 0\n  second: bv32 offset 4\n',
        r'field "demo::Pair::second" in "c:@N@demo@S@Pair"',
        r'loop "while" in "c:@N@demo@F@count_twice#I#"\n.*\n  at "demo.cpp" 20:3-21:18',
        r'function "demo::twice"',
    ]:
        expect(re.search(wanted, text), f"not in the package: {wanted}\n{text}")

    files = ["--package", package, "--listing", listing]
    shown = run(STEMMA, "show", "demo::sum", *files, "--source", package.parent / "project").stdout
    expect(re.search(r"14 \|     total \+= values\[i\];\n.*\n(.*\n)*.*add nsw i32", shown), shown)
    # The listing of one package does not pass for that of another.
    changed, _, _ = ingest(scratch / "changed", "after.cpp")
    mixed = run(STEMMA, "show", "--coverage", "--package", changed, "--listing", listing, ok=False)
    expect("another package" in mixed.stderr, "a foreign listing was accepted")

    # Two commits, and what becomes of each anchor.
    repository = scratch / "repository"
    repository.mkdir()
    git = ["git", "-C", repository, "-c", "user.name=test", "-c", "user.email=test@localhost"]
    run(*git, "init", "--quiet")
    for case in ["before.cpp", "after.cpp"]:
        shutil.copy(CASES / case, repository / "demo.cpp")
        run(*git, "add", ".")
        run(*git, "commit", "--quiet", "-m", case)
    details = scratch / "details.tsv"
    run(STEMMA, "anchors", "--history", "HEAD~1..HEAD", "--repository", repository, "--adapter", ADAPTER,
        "--configure", f"'{sys.executable}' '{__file__}' '{STEMMA}' '{ADAPTER}' '{CLANG}'",
        "--work", scratch / "work", "--details", details)
    rows = [line.split("\t") for line in details.read_text().splitlines()[1:]]
    found = {row[7]: (row[3], row[8].rpartition("@")[2]) for row in rows}
    f = "c:@N@demo@F@"
    for anchor, wanted in {
        f + "sum#*1I#I#": ("Changed", "sum#*1I#I#"),
        f + "sum#*1I#I#/0": ("Matched", "sum#*1I#I#/0"),
        f + "count_twice#I#/0": ("Moved", "count_twice#I#/1"),
        # The second loop now has another limit, and the first is in its place.
        f + "count_twice#I#/1": ("Orphaned", ""),
        # A copy was added, so which of the two it is cannot be known.
        f + "copies#I#/0": ("Changed", "copies#I#/0"),
        f + "untouched#I#": ("Matched", "untouched#I#"),
        f + "renamed_away#I#": ("Orphaned", ""),
        "c:@N@demo@S@Pair": ("Changed", "Pair"),
        "c:@N@demo@S@Pair@FI@second": ("Matched", "second"),
    }.items():
        expect(found.get(anchor) == wanted, f"{anchor}: expected {wanted}, got {found.get(anchor)}")
    print("ingest, show and anchors: passed")


if "STEMMA_CHECKOUT" in os.environ:  # called back by `stemma anchors`
    configure(Path(os.environ["STEMMA_CHECKOUT"]), Path(os.environ["STEMMA_CONFIG"]))
else:
    with tempfile.TemporaryDirectory() as directory:
        main(Path(directory).resolve())
