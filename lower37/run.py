"""Reproduce the computer-assisted 37-CNOT bound. Run from any directory."""

import os
import platform
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
# Cross-checks against the first implementation of the enumeration.
HALVES = [
    (4, 7, 7, 1211),
    (4, 8, 8, 1907),
    (4, 9, 9, 2845),
    (6, 8, 2, 14202),
    (8, 7, 1, 22529),
]
MATCHINGS = {11: 1217395, 12: 1674652, 13: 0}


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def weight(word):
    return bin(word).count("1")  # noqa: FURB161 - support Python 3.9


def code_checks():
    # The 12 cyclic generators all have odd pairwise dot products,
    # including their self products. The even subcode is the dual.
    generators = [3189 << j for j in range(12)]
    require(
        all(weight(x & y) % 2 for x in generators for y in generators),
        "incorrect generator Gram matrix",
    )
    words = {0}
    for g in generators:
        words |= {w ^ g for w in words}
    even = {w for w in words if weight(w) % 2 == 0}
    require(len(words) == 4096 and len(even) == 2048, "incorrect code dimension")
    require(min(weight(w) for w in words if w) == 7, "incorrect distance")
    require(min(weight(w) for w in even if w) == 8, "incorrect dual distance")
    print("Golay code and even subcode checked. Distances 7 and 8.", flush=True)


def run_lean():
    subprocess.run(
        ["lake", "build", "Bound.Charge"],
        cwd=ROOT,
        check=True,
        stdout=subprocess.DEVNULL,
    )
    result = subprocess.run(
        ["lake", "env", "lean", "lower37/Localized.lean"],
        cwd=ROOT,
        text=True,
        check=True,
        capture_output=True,
    )
    print(result.stdout, end="", flush=True)
    require("sorryAx" not in result.stdout, "incomplete Lean proof")


def make_files(directory):
    compiler = os.environ.get("CXX", "c++")
    native = (
        "-mcpu=native"
        if platform.machine() in ("aarch64", "arm64")
        else "-march=native"
    )
    for name in ["halves", "join", "weights"]:
        subprocess.run(
            [
                compiler,
                "-std=c++17",
                "-O3",
                native,
                "-Wall",
                "-Wextra",
                "-Wpedantic",
                str(HERE / (name + ".cpp")),
                "-o",
                str(directory / name),
            ],
            check=True,
        )
    for n, r, limit, count in HALVES:
        out = directory / f"c{n}_{r}.txt"
        with out.open("wb") as f:
            result = subprocess.run(
                [str(directory / "halves"), str(n), str(r), str(limit)],
                stdout=f,
                stderr=subprocess.PIPE,
                text=True,
                check=True,
            )
        print(result.stderr, end="", flush=True)
        with out.open("rb") as f:
            require(sum(1 for _ in f) == count, "unexpected number of sides")


def check_size(directory, s):
    path = directory / f"graphs{s}.txt"
    with path.open("wb") as f:
        result = subprocess.run(
            [str(directory / "join"), str(s)],
            cwd=directory,
            stdout=f,
            stderr=subprocess.PIPE,
            text=True,
            check=True,
        )
    print(result.stderr, end="", flush=True)
    require(f" {MATCHINGS[s]} matchings," in result.stderr, "matching count differs")
    with path.open("rb") as f:
        count = sum(1 for _ in f)
    require(
        (count == 0) == (s == 13), "unexpected empty list or unexpected s=13 candidate"
    )
    require(f" {count} graphs to check." in result.stderr, "incomplete graph list")
    if not count:
        return 0
    with path.open("rb") as f:
        result = subprocess.run(
            [str(directory / "weights")],
            stdin=f,
            stdout=subprocess.PIPE,
            text=True,
            check=True,
        )
    require(result.stdout.startswith(f"{count} graphs rejected,"), "incomplete check")
    print(f"s={s}. {result.stdout}", end="", flush=True)
    return count


def main():
    code_checks()
    run_lean()
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        make_files(directory)
        check_size(directory, 13)
        with ThreadPoolExecutor(max_workers=2) as workers:
            counts = list(workers.map(lambda s: check_size(directory, s), [11, 12]))
        print(f"All {sum(counts):,} candidate graphs excluded.")


if __name__ == "__main__":
    main()
