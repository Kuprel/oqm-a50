#!/usr/bin/env python3
"""Optional SAT searches near the two A50 schedules. No solver result enters Lean.

Each wire has two 23-bit columns giving its X and Z entries over the 23 target
generators. A local Clifford can permute the three forms x, z and x XOR z.
Working backwards across an entangler keeps one form on each side and adds
it to the other wire's complementary form. Exchanging the two complements
is immaterial up to the next local Clifford. Each suffix gate can also be
deleted. The freely chosen first layer can prepare singles and Bell pairs.
"""

import argparse
from functools import lru_cache
from itertools import combinations, permutations
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from check import CASES, ROOT, read_qasm, span, cyclic_dual, require

# Columns in a choice of binary basis for the target. Check both row spaces
# independently of any preparation circuit before running a solver.
X = [
    33,
    191,
    1028,
    12,
    1642,
    1296,
    144,
    777,
    64,
    528,
    1479,
    520,
    1074,
    1413,
    448,
    173,
    875,
    70,
    736,
    1808,
    992,
    19,
    1054,
]
Z = [
    2185,
    3620,
    512,
    4041,
    131,
    114,
    2,
    276,
    40,
    1059,
    1010,
    68,
    2305,
    880,
    24,
    3756,
    403,
    706,
    1036,
    1139,
    1052,
    2052,
    3841,
]


def rows(cols, count):
    return [sum(((v >> i) & 1) << j for j, v in enumerate(cols)) for i in range(count)]


def solve(layers, budget, free, limit):
    pair = [gate for layer in layers[free:] for gate in layer]
    # Literal 1 is true. Literal -1 is false.
    n = 1
    cl = [[1]]
    ax = []
    off = []

    def fresh():
        nonlocal n
        n += 1
        return n

    def clause(*k):
        if 1 in k:
            return
        cl.append([i for i in k if i != -1])

    @lru_cache(None)
    def xor(a, b):
        if a == 1:
            return -b
        if a == -1:
            return b
        if b == 1:
            return -a
        if b == -1:
            return a
        if a == b:
            return -1
        if a == -b:
            return 1
        v = fresh()
        for s, t in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
            clause(s * a, t * b, -s * t * v)
        return v

    def plus(a, b):
        return tuple(xor(i, j) for i, j in zip(a, b))

    def one():
        vals = [fresh() for _ in range(3)]
        cl.append(vals)
        for a, b in combinations(vals, 2):
            cl.append([-a, -b])
        return vals

    def select(vs, m):
        r = []
        for tri in zip(*vs):
            if len(set(tri)) == 1:
                r.append(tri[0])
                continue
            if len(tri) == 3 and all(abs(q) == 1 for q in tri):
                s = sum(tri)
                r.append(-s * m[tri.index(-s)])
                continue
            v = fresh()
            for i, u in zip(m, tri):
                clause(-i, -u, v)
                clause(-i, u, -v)
            r.append(v)
        return tuple(r)

    # Pick a retained form and one of its two complements.
    def choose(data, d):
        x, y = data
        z = plus(x, y)
        m = one()
        ax.append(m)
        cl.append([-d, m[0]])
        return select((x, y, z), m), select((y, z, x), m)

    def mask(v, d):
        r = []
        for i in v:
            if abs(i) == 1:
                r.append(-d if i == 1 else -1)
                continue
            b = fresh()
            cl.extend([[-b, -d], [-b, i], [b, d, -i]])
            r.append(b)
        return tuple(r)

    bit = lambda x: tuple(1 if x >> i & 1 else -1 for i in range(23))
    data = [(bit(x), bit(z << 11)) for x, z in zip(X, Z)]
    for i, j in reversed(pair):
        d = fresh()
        off.append(d)
        a, b = choose(data[i], d)
        c, e = choose(data[j], d)
        data[i] = (a, plus(b, mask(c, d)))
        data[j] = (c, plus(e, mask(a, d)))
    # When both initial layers are free, guess a disjoint second matching.
    middle = {}
    if free == 2:
        middle = {(i, j): fresh() for i, j in combinations(range(23), 2)}
        flags = []
        opts = []
        for i in range(23):
            tmp = fresh()
            opts.append(tmp)
            flags.append(
                [middle[min(i, j), max(i, j)] for j in range(23) if j != i] + [tmp]
            )
            cl.append(flags[-1])
            for x, y in combinations(flags[-1], 2):
                cl.append([-x, -y])
        st = [choose(data[i], opts[i]) for i in range(23)]
        for i in range(23):
            t = select([st[j][0] for j in range(23) if j != i] + [[-1] * 23], flags[i])
            data[i] = st[i][0], plus(t, st[i][1])
    # A singleton has a vanishing local form. A Bell pair has matching
    # two-dimensional spans. Try each permutation of the three forms.
    pairs = []
    q = [[] for _ in data]
    val = [(x, y, plus(x, y)) for x, y in data]
    for i, j in combinations(range(23), 2):
        p = fresh()
        q[i].append(p)
        q[j].append(p)
        pairs.append((i, j, p))
        p0 = []
        for a, b, _ in permutations(range(3)):
            v = fresh()
            p0.append(v)
            for l, r in [(val[i][0], val[j][a]), (val[i][1], val[j][b])]:
                for t, u in zip(l, r):
                    clause(-v, -t, u)
                    clause(-v, t, -u)
            clause(-v, p)
        cl.append([-p] + p0)
    for i in range(23):
        for l in val[i]:
            v = fresh()
            q[i].append(v)
            for a in l:
                clause(-v, -a)
        cl.append(q[i])
        for u, v in combinations(q[i], 2):
            cl.append([-u, -v])
    cl.extend(
        CardEnc.atmost(
            lits=[-d for d in off] + [z for x, y, z in pairs] + list(middle.values()),
            bound=budget,
            top_id=n,
            encoding=EncType.seqcounter,
        ).clauses
    )
    with Solver(name="cadical195", bootstrap_with=cl) as solver:
        if limit:
            solver.conf_budget(limit)
            result = solver.solve_limited()
        else:
            result = solver.solve()
        print(
            {True: "SAT", False: "UNSAT", None: "UNKNOWN"}[result],
            solver.accum_stats()["conflicts"],
            "conflicts",
            flush=True,
        )
        if result:
            model = set(solver.get_model())
            first = [(i, j) for i, j, t in pairs if t in model]
            second = [k for k, t in middle.items() if t in model]
            keep = [d not in model for d in off]
            require(len(first) + len(second) + sum(keep) <= budget, "over budget")
            print("First layer", first)
            if free == 2:
                print("Second layer", second)
            print(
                "Suffix in original order",
                [p for p, h in zip(pair, reversed(keep)) if h],
            )
            print(
                "Local form indices in reverse sweep order",
                [next(i for i, b in enumerate(a) if b in model) for a in ax],
            )
        return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--budget", type=int, default=42)
    p.add_argument(
        "--free",
        type=int,
        choices=[1, 2],
        default=1,
        help="how many initial matching layers may be fully replaced",
    )
    p.add_argument(
        "--depth", type=int, choices=[5, 6], help="select one of the two schedules"
    )
    p.add_argument(
        "--limit", type=int, default=0, help="solver conflict limit, zero for unlimited"
    )
    args = p.parse_args()
    require(span(rows(X, 11)) == cyclic_dual(), "wrong X space")
    require(span(rows(Z, 12)) == span([3189 << i for i in range(12)]), "wrong Z space")
    for name, total, widths in reversed(CASES):
        if args.depth and args.depth != len(widths):
            continue
        file = ROOT / "circuits" / f"golay_{total}cx_d{len(widths)}.qasm"
        _, layers = read_qasm(file)
        print(
            file.name,
            "budget",
            args.budget,
            "free initial layers",
            args.free,
            flush=True,
        )
        solve(layers, args.budget, args.free, args.limit)
