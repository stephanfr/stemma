#!/usr/bin/env python3
"""Compiles a pinned target project to LLVM IR.

    target.py fetch NAME --root DIR             clone the pinned commits into DIR
    target.py compile-commands NAME --root DIR  write compile_commands.json
    target.py ir NAME --root DIR                the same, then compile each entry to IR
    target.py config NAME --root DIR            the same, and a configuration for `stemma ingest`
    target.py release-config NAME --root DIR    the same for the flags of a release, for
                                                `stemma facts export`; into build/release/NAME
    target.py history-config NAME --root DIR    a configuration for one commit of the
                                                project, for `stemma anchors`
    target.py fetch-history NAME --root DIR     clone the projects with their history into DIR

DIR holds the project and the projects it includes, side by side. NAME is a
file in targets/. The output goes to build/targets/NAME; the projects
themselves are only read.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

STEMMA = Path(__file__).resolve().parents[2]
ORIGIN = "https://github.com/stephanfr"


def git(directory, *arguments):
    return subprocess.run(
        ["git", "-C", str(directory), *arguments], check=True, stdout=subprocess.PIPE, text=True
    ).stdout.strip()


def fetch(target, root):
    for name, commit in target["commits"].items():
        directory = root / name
        if directory.exists():
            continue  # never touch a checkout that may hold someone's work
        directory.mkdir(parents=True)
        git(directory, "init", "--quiet")
        git(directory, "fetch", "--quiet", "--depth=1", f"{ORIGIN}/{name}", commit)
        git(directory, "checkout", "--quiet", "--detach", "FETCH_HEAD")


def fetch_history(target, root):
    root.mkdir(parents=True, exist_ok=True)
    for name in target["commits"]:
        if not (root / name).exists():
            git(root, "clone", "--quiet", f"{ORIGIN}/{name}", name)


def history_config(target, root):
    """The project is as `stemma anchors` checked it out. The projects it includes
    are as they were on the day of that commit."""
    checkout, work = Path(os.environ["STEMMA_CHECKOUT"]), Path(os.environ["STEMMA_WORK"])
    side_by_side = work / "root"
    side_by_side.mkdir(exist_ok=True)
    day = git(checkout, "log", "-1", "--format=%cI")
    for name in target["commits"]:
        place = side_by_side / name
        if place.exists():
            continue
        if name == target["repository"]:
            place.symlink_to(checkout)
            continue
        commit = git(root / name, "rev-list", "-1", "--first-parent", f"--before={day}", "HEAD")
        if not commit:
            sys.exit(f"{name} has no commit before {day}")
        git(side_by_side, "clone", "--quiet", "--shared", "--no-checkout", str(root / name), name)
        git(place, "checkout", "--quiet", "--detach", commit)
    compile_commands(target, side_by_side, work)
    config(target, side_by_side, work, may_fail=True)


def check_commits(target, root):
    for name, commit in target["commits"].items():
        directory = root / name
        if not (directory / ".git").exists():
            sys.exit(f"{directory} is not a git checkout")
        if (actual := git(directory, "rev-parse", "HEAD")) != commit:
            sys.exit(f"{directory} is at {actual}, but targets/ pins {commit}")
        if changes := git(directory, "status", "--porcelain"):
            sys.exit(f"{directory} has uncommitted changes:\n{changes}")


def clang():
    versions = (STEMMA / "tools/versions.env").read_text()
    major = re.search(r"^LLVM_MAJOR=(\d+)$", versions, re.MULTILINE)[1]
    return f"/usr/lib/llvm-{major}/bin/clang++"


def compile_commands(target, root, out, flags="checked"):
    project = (root / target["repository"]).resolve()
    sources = sorted(project.glob(target["sources"]))
    if not sources:
        sys.exit(f"no {target['sources']} in {project}")
    # Each header on its own as well: templates that no source uses are seen
    # only there.
    headers = [
        header
        for header in sorted(project.glob(target["headers"]))
        if header.is_file()
        and header.suffix.lower() != ".md"
        and str(header.relative_to(project)) not in target["not_headers"]
    ]
    include = [f"-I{(root / directory).resolve()}" for directory in target["include"]]
    commands = []
    for source in sources + headers:
        output = str(out / "obj" / source.relative_to(project)) + ".o"
        language = ["-x", "c++"] if source in headers else []
        arguments = [clang(), *target["flags"], *target[flags], *include, *language, "-c", str(source), "-o", output]
        commands.append(
            {"directory": str(project), "file": str(source), "output": output, "arguments": arguments}
        )
    out.mkdir(parents=True, exist_ok=True)
    (out / "compile_commands.json").write_text(json.dumps(commands, indent=2) + "\n")


def config(target, root, out, may_fail=False, release=False):
    names = sorted(target["commits"], key=lambda name: name != target["repository"])
    roots = [
        {"name": name, "path": str(root / name), "revision": git(root / name, "rev-parse", "HEAD")}
        for name in names
    ]
    content = {"roots": roots, "compile_commands": str(out / "compile_commands.json")}
    if release:
        content["release"] = True
    if may_fail:
        # Old commits hold code that GCC accepted and Clang does not. An anchor in
        # a file that stops compiling counts as orphaned.
        commands = json.loads((out / "compile_commands.json").read_text())
        content["may_fail"] = [c["file"] for c in commands]
        # Anchors need no programs.
        content["symbols_only"] = True
    (out / "ingest.json").write_text(json.dumps(content, indent=2) + "\n")


def compile_to_ir(out):
    # Read back, so that what is tested is the file itself.
    commands = json.loads((out / "compile_commands.json").read_text())

    def compile_one(command):
        ir = Path(command["output"].replace(str(out / "obj"), str(out / "ir"), 1)).with_suffix(".ll")
        ir.parent.mkdir(parents=True, exist_ok=True)
        ir.unlink(missing_ok=True)
        arguments = command["arguments"][:-1] + [str(ir)]
        arguments += ["-S", "-emit-llvm", "-g", "-Xclang", "-disable-llvm-passes"]
        result = subprocess.run(arguments, cwd=command["directory"], stderr=subprocess.PIPE, text=True)
        if result.returncode:
            return command["file"], result.stderr, 0
        return command["file"], None, len(re.findall(r"^define ", ir.read_text(), re.MULTILINE))

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(compile_one, commands))
    failures = [(file, error) for file, error, _ in results if error is not None]
    for file, error in failures:
        print(f"{file} does not compile:\n{error}", file=sys.stderr)
    if failures:
        sys.exit(f"{len(failures)} of {len(results)} files failed")
    print(f"{len(results)} files compiled to IR, {sum(n for *_, n in results)} function definitions")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=["fetch", "compile-commands", "ir", "config", "release-config", "history-config",
                                           "fetch-history"])
    parser.add_argument("name")
    parser.add_argument("--root", type=Path, required=True)
    options = parser.parse_args()
    root = options.root.resolve()
    target = tomllib.loads((STEMMA / "targets" / f"{options.name}.toml").read_text())
    out = STEMMA / "build/targets" / options.name

    if options.action == "fetch-history":
        return fetch_history(target, root)
    if options.action == "history-config":
        return history_config(target, root)
    if options.action == "fetch":
        fetch(target, root)
    check_commits(target, root)
    if options.action == "release-config":
        out = STEMMA / "build/release" / options.name
        compile_commands(target, root, out, "release")
        return config(target, root, out, release=True)
    if options.action != "fetch":
        compile_commands(target, root, out)
    if options.action == "ir":
        compile_to_ir(out)
    if options.action == "config":
        config(target, root, out)


main()
