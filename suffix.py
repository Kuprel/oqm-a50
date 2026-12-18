"""Enumerate possible opening matchings for the suffix of A50.Five.

The core tests only necessary conditions. It can certify an empty family.
A nonempty result requires an independent circuit verification.
"""

import os
import subprocess
import tempfile
from pathlib import Path

from check import ROOT, lean_data, read_qasm, require


def popcount(mask):
    # The project also runs with the system Python 3.9.
    return bin(mask).count("1")  # noqa: FURB161


def enumerate_options(suffix):
    """Propagate target stabilizer constraints for each possible first pair."""
    require(len(suffix) == 22, "Expected the 22 gates of the Five suffix")
    spec = "".join(f"{a} {b}\n" for a, b in suffix)
    with tempfile.TemporaryDirectory() as folder:
        binary = Path(folder) / "suffix"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                str(ROOT / "suffix.cpp"),
                "-o",
                str(binary),
            ],
            check=True,
        )
        run = subprocess.run(
            [str(binary)], input=spec, text=True, capture_output=True, check=False
        )
        print(run.stderr, end="")
        run.check_returncode()
        return [tuple(map(int, line.split())) for line in run.stdout.splitlines()]


def covers(options):
    """Cover all 23 wires once and choose one idle wire in each matching.

    A row (i, j, a, b, mask) fixes the first edge i-j and the second
    partners a, b of its endpoints. If i == j the first matching leaves
    that wire idle and a == b. A wire paired with itself in the second
    matching is idle. A set bit marks an indispensable suffix gate.
    """
    required = [0] * 25
    touch = [0] * 23
    edge = {}
    covers_mask = []
    for n, (i, j, a, b, _) in enumerate(options):
        bit = 1 << n
        fields = (1 << i) | (1 << j) | ((i == j) << 23) | ((i == a or j == b) << 24)
        covers_mask.append(fields)
        for k in range(25):
            if fields >> k & 1:
                required[k] |= bit
        for u, v in [(i, a), (j, b)]:
            touch[u] |= bit
            touch[v] |= bit
            edge[u, v] = edge[v, u] = edge.get((u, v), 0) | bit

    conflicts = []
    for n, (i, j, a, b, _) in enumerate(options):
        reject = required[i] | required[j]
        for k in [23, 24]:
            if covers_mask[n] >> k & 1:
                reject |= required[k]
        for u, v in [(i, a), (j, b)]:
            # Two rows may agree on an edge, but no endpoint can have
            # two different partners in the second matching.
            reject |= (touch[u] | touch[v]) & ~edge[u, v]
        conflicts.append(reject)

    def visit(uncovered, allowed, chosen, forced):
        if not uncovered:
            yield frozenset(chosen), forced
            return
        # Branch on the uncovered requirement with the fewest options.
        branches = min(
            (allowed & required[k] for k in range(25) if uncovered >> k & 1),
            key=popcount,
        )
        while branches:
            bit = branches & -branches
            branches ^= bit
            n = bit.bit_length() - 1
            yield from visit(
                uncovered ^ covers_mask[n],
                allowed & ~conflicts[n],
                chosen + [options[n][:4]],
                forced | options[n][4],
            )

    yield from visit((1 << 25) - 1, (1 << len(options)) - 1, [], 0)


def check_layout(rows):
    """Reconstruct both matchings directly from a surviving cover."""
    first, second = {}, {}
    for i, j, a, b in sorted(rows):
        require(i not in first and j not in first, "First matching collision")
        first[i], first[j] = j, i
        second[i], second[j] = a, b
    for matching in (first, second):
        require(set(matching) == set(range(23)), "Missing wire")
        require(all(matching[v] == k for k, v in matching.items()), "Invalid matching")
        require(sum(k == v for k, v in matching.items()) == 1, "Wrong matching size")
    return tuple(
        tuple(sorted((i, j) for i, j in m.items() if i < j)) for m in (first, second)
    )


def main():
    circuit = read_qasm(ROOT / "circuits" / "golay_44cx_d5.qasm")
    require(circuit == lean_data("Five"), "Mismatch with A50.Five")
    _, layers = circuit
    expected = tuple(tuple(sorted(tuple(sorted(e)) for e in l)) for l in layers[:2])
    suffix = [gate for layer in layers[2:] for gate in layer]
    options = enumerate_options(suffix)
    print(f"Retained {len(options)} local options for the two opening matchings.")
    candidates = [(check_layout(r), mask) for r, mask in covers(options)]
    layouts = {layout for layout, _ in candidates}
    require(expected in layouts, "Lost the known 44-CNOT witness")
    require(len(layouts) == len(candidates), "Duplicate covers")
    print(f"Retained {len(layouts)} opening layouts including A50.Five.")
    for budget in (42, 43, 44):
        count = sum(22 + popcount(m) <= budget for _, m in candidates)
        print(f"At most {budget} CNOTs in this family leaves {count} possible layouts.")
    require(
        all(m == (1 << 22) - 1 for _, m in candidates),
        "At least one layout still allows a deletion.",
    )
    print("Every surviving layout needs all 22 suffix gates.")
    print(
        "Scope is restricted to the ordered suffix of A50.Five with optional deletions."
    )


if __name__ == "__main__":
    main()
