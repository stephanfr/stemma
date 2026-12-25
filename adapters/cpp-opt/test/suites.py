#!/usr/bin/env python3
"""Builds a verified project like a release, and runs its own tests on it.

    suites.py NAME --root DIR --compiler clang|gcc [--facts FILE [--audit]] [--stemma STEMMA]

The library is compiled with its release flags for the bare-metal target. The
tests around it are compiled for AArch64 Linux and run under QEMU. All of it is
also linked into an image for the bare metal. DIR holds
the checkouts, as for target.py; they are only read. The output goes to
build/release/NAME.
"""

import argparse
import os
import platform
import re
import resource
import shutil
import subprocess
import sys
import time
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

STEMMA = Path(__file__).resolve().parents[3]
VERSIONS = dict(re.findall(r"^(\w+)=(\S+)$", (STEMMA / "tools/versions.env").read_text(), re.MULTILINE))
LLVM = Path(f"/usr/lib/llvm-{VERSIONS['LLVM_MAJOR']}/bin")
ARM = Path(f"/opt/arm-gnu-toolchain-{VERSIONS['ARM_GCC_VERSION']}-x86_64-aarch64-none-elf")
CPPUTEST = Path("/opt/cpputest-aarch64")
PLUGIN = STEMMA / "build/cpp/cpp-opt/stemma-facts.so"
NATIVE = platform.machine() == "aarch64"
# As in the projects' Makefile.toolchain.native.mk.
# What can be is as in a release, for the sake of the templates.
TEST_FLAGS = ["-std=c++20", "-fno-rtti", "-fno-exceptions", "-fno-unwind-tables", "-O2", "-w",
              "-mcpu=cortex-a53", "-mstrict-align", "-mno-outline-atomics", "-fno-builtin",
              "-fno-threadsafe-statics", "-fno-stack-protector",
              "-DCPPUTEST_USE_STD_CPP_LIB=0", "-DCPPUTEST_USE_STD_C_LIB=1", "-DCHAR_BIT=8",
              "-DCPPUTEST_HAVE_LONG_LONG_INT=0", "-DCPPUTEST_USE_MEM_LEAK_DETECTION=0"]


def run(command, **options):
    result = subprocess.run([str(c) for c in command], capture_output=True, text=True, errors="replace", **options)
    if result.returncode:
        sys.exit(f"{' '.join(map(str, command))}\nended with {result.returncode}\n"
                 f"{result.stdout[-4000:]}{result.stderr[-4000:]}")
    return result


class Build:
    def __init__(self, options, target):
        self.target, self.clang = target, options.compiler == "clang"
        self.root = options.root.resolve()
        self.project = self.root / target["repository"]
        self.includes = [f"-I{self.root / d}" for d in target["include"]]
        self.defines = [f"-D{d}" for d in target["tests"]["defines"]]
        kind = options.compiler
        self.plugin = []
        if options.facts:
            kind += "-audit" if options.audit else "-facts"
            self.reports = STEMMA / "build/release" / options.name / kind / "reports"
            shutil.rmtree(self.reports, ignore_errors=True)  # they are about other facts
            self.plugin = [f"-fplugin={PLUGIN}", f"-fpass-plugin={PLUGIN}",
                           "-mllvm", f"-stemma-facts={options.facts.resolve()}",
                           "-mllvm", f"-stemma-report={self.reports}"]
            self.plugin += ["-mllvm", "-stemma-audit"] if options.audit else []
        self.out = STEMMA / "build/release" / options.name / kind
        self.out.mkdir(parents=True, exist_ok=True)

    def library(self, source, output, extra):
        """As in a release."""
        if self.clang:
            compiler = [LLVM / "clang++", *self.target["flags"], *self.target["release"], *self.plugin]
        else:
            known = [f for f in self.target["flags"] if not f.startswith("--target") and f != "-nostdlibinc"]
            compiler = [ARM / "bin/aarch64-none-elf-g++", *known, *self.target["release"]]
        return [*compiler, "-w", *extra, *self.includes, "-c", source, "-o", output]

    def test(self, source, output, extra):
        if self.clang:
            # Clang 23 refuses a call of a protected member that GCC and older
            # versions of Clang accept.
            compiler = [LLVM / "clang++", "--target=aarch64-linux-gnu", "-fno-access-control", *self.plugin]
        else:
            compiler = ["g++" if NATIVE else "aarch64-linux-gnu-g++"]
        return [*compiler, *TEST_FLAGS, *extra, *self.defines,
                *(f"-I{self.project / d}" for d in self.target["tests"]["include"]),
                *self.includes, f"-I{CPPUTEST / 'include'}", "-c", source, "-o", output]

    def c(self, source, output, extra):
        compiler = [LLVM / "clang", "--target=aarch64-linux-gnu"] if self.clang else ["aarch64-linux-gnu-gcc"]
        return [*compiler, "-std=c17", "-O2", "-w", *extra, *self.includes, "-c", source, "-o", output]

    def suite(self, name, suite):
        """The compile commands, the objects and the program of a suite."""
        out = self.out / name
        out.mkdir(exist_ok=True)
        extra = [f"-I{self.project / d}" for d in suite.get("include", [])]
        extra += [f"-D{d}" for d in suite.get("defines", [])]
        commands, library = [], []

        def add(kind, sources):
            for source in sources:
                output = out / (str(source.relative_to(self.root)).replace("/", "_") + ".o")
                arguments = extra + (self.defines if kind == self.library else [])
                commands.append((output, kind(source, output, arguments)))
                if kind == self.library:
                    library.append(output)

        for repository in self.target["commits"]:
            directory = self.root / repository / "src"
            add(self.library, sorted(directory.glob("*.cpp")))
            add(self.c, sorted((directory / "c").glob("*.c")))
        tests = {path for pattern in suite["sources"] for path in self.project.glob(pattern)}
        tests -= {path for pattern in suite.get("not", []) for path in self.project.glob(pattern)}
        add(self.test, sorted(tests))
        return commands, library, out / "suite"

    def link(self, commands, program):
        """The project itself, then the projects that it uses, as archives. What
        those lack comes from glibc."""
        own = [o for o, _ in commands if o.name.startswith(self.target["repository"] + "_")]
        archive = program.with_name("libothers.a")
        archive.unlink(missing_ok=True)
        run([LLVM / "llvm-ar", "rcs", archive, *(o for o, _ in commands if o not in own)])
        run(["g++" if NATIVE else "aarch64-linux-gnu-g++", "-static", *own, f"-L{CPPUTEST / 'lib'}",
             "-lCppUTest", "-lCppUTestExt", archive, "-lpthread",
             # The first one counts, as in the project's own build.
             "-Wl,--allow-multiple-definition", "-o", program])


# Where a Raspberry Pi 3 starts a 64-bit kernel.
LINKER_SCRIPT = """ENTRY(_start)
SECTIONS {
  . = 0x80000;
  .text : { KEEP(*(.text.start)) *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .init_array : { KEEP(*(.init_array .init_array.*)) }
  .data : { *(.data .data.*) }
  .bss : { *(.bss .bss.* COMMON) }
  /DISCARD/ : { *(.comment .note.* .eh_frame .ARM.*) }
}
"""
# What a kernel has to bring along.
RUNTIME = """extern "C" {
[[gnu::section(".text.start")]] void _start() { while (true) asm volatile("wfe"); }
void __cxa_pure_virtual() { while (true) asm volatile("wfe"); }
void __cxa_atexit() {}
void putchar_(char) {}
void *__dso_handle;
}
"""


def bare_metal(build):
    """Links everything into an image without an operating system, with LLD.
    That finds functions that a compiler expects from its own library."""
    out = build.out / "bare-metal"
    out.mkdir(exist_ok=True)
    (out / "image.ld").write_text(LINKER_SCRIPT)
    (out / "runtime.cpp").write_text(RUNTIME)
    commands = [(out / "runtime.o", build.library(out / "runtime.cpp", out / "runtime.o", []))]
    only_cpp = {"-std=c++20", "-fno-rtti", "-fno-threadsafe-statics"}
    for repository in build.target["commits"]:
        directory = build.root / repository / "src"
        for source in sorted([*directory.glob("*.cpp"), *directory.glob("c/*.c"), *directory.glob("asm/*.S")]):
            output = out / f"{repository}_{source.name}.o"
            command = build.library(source, output, [])
            if source.suffix != ".cpp":
                command = [c for c in command if c not in only_cpp and c not in build.plugin]
                command[0] = LLVM / "clang" if build.clang else ARM / "bin/aarch64-none-elf-gcc"
                command[1:1] = ["-std=c17", "-D_LIBC_LIMITS_H_", "-D__AARCH64_BUILD__"] if source.suffix == ".c" else []
            commands.append((output, command))
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(lambda c: run(c[1]), commands))
    image = out / "image.elf"
    run([LLVM / "ld.lld", "-static", "--no-undefined", "-T", out / "image.ld", *(o for o, _ in commands), "-o", image])
    print(f"{build.out.name} bare metal: linked, {size_of([image])} bytes")


def size_of(objects):
    """Bytes of machine code."""
    lines = run([LLVM / "llvm-size", *objects]).stdout.splitlines()[1:]
    return sum(int(line.split()[0]) for line in lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("name")
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--compiler", choices=["clang", "gcc"], required=True)
    parser.add_argument("--facts", type=Path)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--only", action="append", help="only these suites")
    options = parser.parse_args()
    # Some tests crash on purpose.
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    if options.facts and options.compiler != "clang":
        parser.error("facts are for Clang")
    target = tomllib.loads((STEMMA / "targets" / f"{options.name}.toml").read_text())
    build = Build(options, target)
    bare_metal(build)
    suites = {n: s for n, s in target["tests"]["suites"].items() if not options.only or n in options.only}
    built = {name: build.suite(name, suite) for name, suite in suites.items()}
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(lambda c: run(c[1]), [c for commands, *_ in built.values() for c in commands]))
        list(pool.map(lambda b: build.link(b[0], b[2]), built.values()))

        # Each group of tests in a process of its own, those that take long first.
        def group(job):
            name, group = job
            command = [*([] if NATIVE else ["qemu-aarch64"]), built[name][2], "-sg", group]
            result = subprocess.run([str(c) for c in command], cwd=build.out, capture_output=True,
                                    text=True, errors="replace")
            counts = re.search(r"^OK \(\d+ tests, (\d+) ran, (\d+) checks, (\d+) ignored", result.stdout, re.MULTILINE)
            message = target["tests"].get("known", {}).get(group)
            if message and result.returncode == 1 and message in result.stdout:
                return name, group, [0, 0, 0], ""
            if result.returncode or not counts:
                return name, group, None, f"{result.returncode}\n{result.stdout[-3000:]}{result.stderr[-3000:]}"
            return name, group, [int(n) for n in counts.groups()], ""

        def groups(name):
            command = [*([] if NATIVE else ["qemu-aarch64"]), built[name][2], "-lg"]
            return [(name, g) for g in run(command).stdout.split()]

        start = time.monotonic()
        jobs = [job for found in pool.map(groups, built) for job in found]
        jobs.sort(key=lambda job: "Thread" not in job[1] and "Lockfree" not in job[1])
        results = list(pool.map(group, jobs))
    failed = [r for r in results if r[2] is None]
    for name, group, _, output in failed:
        print(f"FAILED: {build.out.name} {name} {group} ended with {output}")
    for name, (_, library, _) in built.items():
        counts = [r[2] for r in results if r[0] == name and r[2]]
        known = sum(r[0] == name and r[2] == [0, 0, 0] for r in results)
        ran, checks, ignored = (sum(c[n] for c in counts) for n in range(3))
        print(f"{build.out.name} {name}: {ran} tests passed, {known} failed as known, "
              f"{ignored} ignored, {checks} checks, "
              f"{size_of(library)} bytes of library code")
    print(f"{time.monotonic() - start:.0f} s for the tests")
    sys.exit(bool(failed))


if __name__ == "__main__":
    main()
