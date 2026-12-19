#!/usr/bin/env python3
"""Independent arithmetic checks for A50.tex. Only --lean needs an installed toolchain."""
import argparse
from collections import Counter
from itertools import combinations, product
import re
import subprocess

from check import CASES, G, N, ROOT, cyclic_dual, lean_data, require, span, verify
from lower37 import short


def numbers(s):
    return [int(n) for n in s.split(",")]


def read_paper(tex):
    hs, = re.findall(r"^\\pluswires\{([\d, ]+)\}$", tex, re.M)
    layers = []
    pair = re.compile(r"\\gate\{(\d+)\}\{(\d+)\}")
    for step, size, row in re.findall(r"^\\layer\{(\d+)\}\{(\d+)\}\{(.*)\}$", tex, re.M):
        require(not pair.sub("", row).strip(), "unrecognized gate in paper")
        layers.append([(int(c), int(t)) for c, t in pair.findall(row)])
        require(int(step) == len(layers) and int(size) == len(layers[-1]), "printed step or width")
    masks = [n for row in re.findall(r"^\\maskrow\{([\d, ]+)\}", tex, re.M) for n in numbers(row)]
    require((numbers(hs), layers) == lean_data("Five"), "paper and Lean schedules differ")
    return masks


def reduce_rows(rows):
    """Follow the descending pivot order specified on page 2."""
    rows = rows.copy()
    for j in range(22, 10, -1):
        pivot = next((x for x in rows if x >> j == 1), None)
        if pivot is not None:
            rows.remove(pivot)
            rows = [pivot] + [x ^ pivot if (x >> j) & 1 else x for x in rows]
    return rows


def code_checks(masks):
    generator = sum(1 << i for i in G)
    checks = [generator << j for j in range(12)]
    require(generator == 3189 and reduce_rows(checks) == masks, "printed parity masks")
    code, dual = span(checks), cyclic_dual()
    require(len(code) == 4096 and len(dual) == 2048 and dual < code, "code dimensions or inclusion")

    def weight(x):
        return bin(x).count("1")

    require(min(map(weight, code - {0})) == 7 and min(map(weight, dual - {0})) == 8, "distances")
    sevens = [x for x in code if weight(x) == 7]
    require(len(sevens) == 253, "number of weight-seven words")
    require(all(weight(x & row) % 2 for x in sevens for row in checks), "weight-seven checks")
    require(max(weight(x & y) for x, y in combinations(sevens, 2)) == 3, "overlap of supports")
    print("Distances 7 and 8. All 253 weight-seven supports pass the syndrome and overlap tests.")
    return code - {0}


def limited_support(gates, wire):
    """Overestimate both components of a Pauli, allowing any further omissions."""
    x = z = 1 << wire
    for c, t in gates:
        x |= ((x >> c) & 1) << t
        z |= ((z >> t) & 1) << c
    return x | z


def schedule_checks(name, masks, nonzero):
    hs, layers = lean_data(name)
    gates = [gate for layer in layers for gate in layer]
    rows = [1 << i for i in range(N)]
    for c, t in reversed(gates):
        rows[t] ^= rows[c]
    require(reduce_rows([x for i, x in enumerate(rows) if i not in hs]) == masks,
            f"{name} inverse circuit disagrees with printed masks")

    # Both components must lie in C. For each omission, find an input whose
    # possible support contains no nonzero codeword. No Lean certificate is read.
    for i in range(len(gates)):
        remaining = gates[:i] + gates[i+1:]
        for wire in range(N):
            mask = limited_support(remaining, wire)
            if all(word & ~mask for word in nonzero):
                break
        else:
            raise ValueError(f"{name} missing deletion obstruction at position {i}")
    print(f"{name} yields all 12 printed masks. Checked all {len(gates)} deletion positions.")


def transfer(w, d, f, h, k):
    """The six rows of the transfer table on page 7."""
    if w == 0 and d == 3:
        return 8
    if w == 0 and d == 2 and f <= 1:
        if not h:
            return 3
        return 4 if f == k == 1 else 5
    if w == 1 and d == 3:
        return 4
    if w == 1 and d == 2 and f <= 2:
        return h
    if w == 1 and d == 1 and f == 2:
        return 1 - k
    return 0


def local_checks():
    ends = range(3)
    counts = Counter()
    for w in product(range(3), repeat=3):
        d = sum(w)
        if d > 3:
            continue
        for a in product(range(4), repeat=3):
            f = [w[i] + a[i] for i in ends]
            if max(f) > 3 or d + max(a) > 4 or d + sum(sorted(a)[1:]) > 5:
                continue
            # (4) only needs (3), before the two restrictions are imposed.
            require(3*d + sum(max(0, v-1) for v in a) <= 6 + sum(max(0, d-v-1) for v in w),
                    f"inequality (4) failed for {w}, {a}")
            h = [int(any(a[j] >= 2 for j in ends if j != i)) for i in ends]
            for k in product(range(2), repeat=3):
                if d == 1 and a == (2, 2, 2) and any(k):
                    continue
                if d == 2 and sorted(a) == [1, 1, 2]:
                    if all(w[i] < 2 and k[i] for i in ends if a[i] == 1):
                        continue
                outgoing = sum(transfer(w[i], d, f[i], h[i], k[i]) for i in ends)
                incoming = sum(transfer(w[i], f[i], d, k[i], h[i]) for i in ends)
                require(11*d + incoming <= 21 + outgoing, f"inequality (5) failed for {w}, {a}, {k}")
                counts[d] += 1
    require(counts == {0: 432, 1: 819, 2: 846, 3: 448}, f"tuple counts changed: {counts}")
    print(f"Inequality (4) passed. Inequality (5) passed for {sum(counts.values()):,} tuples "
          f"with counts by load {dict(counts)}.")


def price_rows():
    first, second, third = short.PRICES
    return first[:23], first[23:], second, third


def check_extension(tex):
    rows = re.findall(r"\\prices\{([\d, ]+)\}", tex)
    require(tuple(tuple(numbers(row)) for row in rows) == price_rows(), "printed price table")
    for claim in (r"37\le g(5)\le44", r"37\le g(D)\le43", "28,418 triples",
                  "205 nondecreasing degree sequences", "43 cases", "In 42 cases",
                  "every circuit needs at least 37 CNOTs"):
        require(claim in tex, f"missing manuscript claim: {claim}")
    short.check_charge()
    short.graph_checks()


def lean_checks(tex, masks):
    # Check the references, then typecheck the key claims with explicit types.
    names = sorted(set(re.findall(r"\\lean\{([\w.]+)\}", tex)))
    lines = ["import A50", "open Golay A50", "set_option maxHeartbeats 10000000",
             "set_option maxRecDepth 4096"]
    lines.extend("#check " + name for name in names)
    lines.extend([
        "example (c : Circuit) (v : ∀ l ∈ c.layers, l.valid) (e : exactRay (output c)) :",
        "    37 ≤ (c.layers.map (fun l => l.gates.length)).sum := A50.count_lower c v e",
        "example : (∀ d b, Achievable d b ↔ (d = 5 ∧ 44 ≤ b) ∨ (6 ≤ d ∧ 43 ≤ b)) ↔",
        "    (¬ Search 42 42 ∧ ¬ Search 5 43) := A50.records_iff",
        f"example : reduceChecks checks = {masks} := by decide +kernel",
    ])
    for name, budget, widths in CASES:
        hs, rounds = lean_data(name)
        c = f"A50.{name}.circuit"
        lines.extend([
            f"example : {c} = hcx {hs} {rounds} := rfl",
            f"example : {c}.layers.map (fun l => l.gates.length) = {widths} := A50.{name}.widths",
            f"example : {c}.layers.length = {len(widths)} ∧ countCX {c} = {budget} ∧",
            f"    (∀ l ∈ {c}.layers, l.valid) ∧ exactRay (output {c}) := A50.{name}.witness",
        ])
    # Exhaustively compare the Python table to the definition used by the kernel.
    for w, d, f, h, k in product(range(3), range(4), range(4), range(2), range(2)):
        bits = f"{str(bool(h)).lower()} {str(bool(k)).lower()}"
        lines.append(f"example : Bound.transfer {w} {d} {f} {bits} = {transfer(w,d,f,h,k)} := rfl")
    for (w, profile), price in short.price_table().items():
        arm = ", ".join(map(str, (w, *profile[1:])))
        lines.append(f"example : Bound.Short.price ⟨{arm}⟩ = {price} := by decide +kernel")
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, text=True,
                          input="\n".join(lines) + "\n", stdout=subprocess.PIPE)
    if proc.returncode:
        print(proc.stdout)
        proc.check_returncode()
    print(f"Lean checked {len(names)} manuscript references, the main statements, "
          "both schedules, the masks, all 192 transfer entries and all 64 prices.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="typecheck references against a built A50")
    args = parser.parse_args()
    source = (ROOT / "A50.tex").read_text(encoding="utf8")
    printed = read_paper(source)
    words = code_checks(printed)
    for case in CASES:
        verify(*case)
        schedule_checks(case[0], printed, words)
    local_checks()
    check_extension(source)
    if args.lean:
        lean_checks(source, printed)
