#!/usr/bin/env python3
"""Compares the IPv4 parser of minimaltcpip between release builds.

    ipv4_demo.py --root DIR --facts FILE

Writes into build/release/ipv4-demo:
    plain.s, facts.s, gcc.s  the machine code of each build
    ipv4_timing              a program for a Raspberry Pi with a 64-bit system,
                             which times the builds
and prints the sizes, and how many instructions a call takes. DIR holds the checkouts, as for target.py.
"""

import argparse
import re
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from types import SimpleNamespace

import suites
from suites import ARM, LLVM, NATIVE, STEMMA, run

OUT = STEMMA / "build/release/ipv4-demo"
SOURCE = "minimaltcpip/src/ipv4.cpp"


def compiled(name, options, target):
    facts = options.facts if name == "facts" else None
    build = suites.Build(SimpleNamespace(name="ipv4-demo", root=options.root, facts=facts, audit=False,
                                         compiler="gcc" if name == "gcc" else "clang"), target)
    output = OUT / f"{name}.o"
    run(build.library(build.root / SOURCE, output, []))
    listing = run([LLVM / "llvm-objdump", "-drC", "--no-show-raw-insn", "--no-leading-addr", output]).stdout
    (OUT / f"{name}.s").write_text(listing.split("\n", 2)[2])
    return build, output


def sizes(output):
    lines = run([LLVM / "llvm-nm", "-SC", "--defined-only", output]).stdout.splitlines()
    parts = [line.split(" ", 3) for line in lines]
    return {re.sub(r" \(\.stemma\..*\)", " (copy)", p[3]): int(p[1], 16)
            for p in parts if len(p) == 4 and p[2] in "tTwW"}


def renamed(name, output):
    """All that this build defines gets a name of its own."""
    defined = run([LLVM / "llvm-nm", "--defined-only", "-gj", output]).stdout.split()
    mine = output.with_suffix(".renamed.o")
    names = [f"--redefine-sym={symbol}={name}_{symbol}" for symbol in defined]
    run([LLVM / "llvm-objcopy", *names, output, mine])
    return mine


def executed(program, build, kind, calls):
    """How many instructions the program executes, start and end included."""
    result = run(["qemu-aarch64", "-one-insn-per-tb", "-d", "exec,nochain", program, build, kind, calls])
    return result.stderr.count("\nTrace ")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--facts", type=Path, required=True)
    options = parser.parse_args()
    target = tomllib.loads((STEMMA / "targets/minimaltcpip.toml").read_text())
    OUT.mkdir(parents=True, exist_ok=True)
    names = ["plain", "facts", "gcc"]
    builds = {name: compiled(name, options, target) for name in names}
    found = {name: sizes(output) for name, (_, output) in builds.items()}
    print(f"{'bytes of code':60}{'Clang':>8}{'facts':>8}{'GCC':>8}")
    for function in sorted(set().union(*found.values())):
        print(f"{function[:58]:60}" + "".join(f"{found[n].get(function, 0) or '-':>8}" for n in names))
    print(f"{'all':60}" + "".join(f"{sum(found[n].values()):8}" for n in names))

    objects = [renamed(name, output) for name, (_, output) in builds.items()]
    # GCC leaves no checksum function of its own to call.
    source, output = OUT / "checksum.cpp", OUT / "checksum.o"
    source.write_text('#include "net_bytes.h"\nauto checksum = &minimaltcpip::internet_checksum;\n')
    run(builds["gcc"][0].library(source, output, []))
    objects.append(renamed("gcc", output))
    build = builds["plain"][0]
    timing = OUT / "timing.o"
    run(build.test(Path(__file__).with_name("ipv4_timing.cpp"), timing, []))
    others = OUT / "others.o"
    run(build.c(build.root / "minimalclib/src/c/assert.c", others, []))
    program = OUT / "ipv4_timing"
    run(["g++" if NATIVE else "aarch64-linux-gnu-g++", "-static", timing, *objects, others, "-o", program])
    print(f"\n{'instructions per call':60}{'Clang':>8}{'facts':>8}{'GCC':>8}")
    kinds = ["parse: 20-byte header", "parse: header with options", "parse: too short"]
    with ThreadPoolExecutor() as pool:
        for kind, text in enumerate(kinds):
            each = pool.map(lambda b: (executed(program, b, kind, 640) - executed(program, b, kind, 0)) / 640, range(3))
            print(f"{text:60}" + "".join(f"{n:8.0f}" for n in each))
    print(f"\n{program}: for a Raspberry Pi with a 64-bit system")


main()
