"""Generate the proof data for Bound.Check.impossible.

Run from the A50 root with Python 3.9 or later. Redirect stdout to a new
file and compare with lower37/Certificate.lean. Only the Lean checker and
the data in Certificate.lean are needed for verification.

A node splits one integer variable at a threshold. Its left subtree assumes
at most that value, its right subtree assumes strictly more. A leaf gives
the index of a necessary inequality that the current bounds violate.
"""

import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations

V = range(10)
stats = Counter()


def price(d):
    return [0, 0, 3, 2][d] if d < 4 else 0


def leaf(kind, *arg):
    stats[kind] += 1
    return (kind, *arg)


def node(v, m, a, b):
    return (v, m, a, b)


def edge(i, j):
    return 10 + 10 * min(i, j) + max(i, j)


def arm(p, j):
    return 110 + 10 * p + j


def cut(s, p=()):
    return leaf("cut", tuple(s), tuple(p))


def special(i):
    return 310 + i


def split_vertices(d, A):
    """Branch on the two pairs of ports exposed by the ends of each tree."""
    stats["graph"] += 1

    @lru_cache(None)
    def masks(x, y):
        # Store the number of additional internal edges needed for a
        # contradiction, assuming one or two partial vertices are selected.
        aux = []
        for k in range(1, 6):
            for s in combinations([i for i in V if i not in (x, y)], k):
                z = sum(d[i] for i in s) + 3 * (1 + (x != y))
                if z > 23:
                    continue
                b = sum(A[i][j] for i, j in combinations(s, 2))
                miss = max(2 + 1 + (x != y), (z - 8 + 1) // 2) - b
                if miss <= 2 * (1 + (x != y)):
                    aux.append((s, miss))
        return aux

    def singles(i):
        vs = [j for j in V for _ in range(A[i][j])]
        assert len(vs) == d[i] and i not in vs
        return [
            (a, b)
            for a in set(combinations(vs, 2))
            for b in set(combinations(vs, 2))
            if not any(a.count(j) + b.count(j) > A[i][j] for j in V)
            and all(sum(z in s for z in e) < w for e in [a, b] for s, w in masks(i, i))
        ]

    # Use two obstructions when possible, since one block can be exceptional.
    # In the last shape only the five rows sharing columns 6..9 are needed.
    # These choices guide the search. The checker verifies every inequality.
    bad = [i for i in V if d[i] >= 4 and not singles(i)]
    if len(bad) >= 2:
        vs = bad[:2]
    else:
        assert d == (3, 4, 4, 5, 5, 5, 5, 5, 5, 5), d
        vs = [1, 2, 3, 4, 5]
    # search over 2 disjoint assignments, allowing at most one exception
    a = [[0] * 10 for _ in range(20)]

    @lru_cache(None)
    def match(x, y, scores):
        for s, miss in masks(x, y):
            if sum(scores[i] for i in s) >= miss:
                return s

    def conflict(p, active):
        for q in [p] + list(active):
            if q != p and q // 2 == p // 2:
                continue
            s = match(
                p // 2, q // 2, tuple(a[p][i] + (a[q][i] if q != p else 0) for i in V)
            )
            if s:
                return cut(s, [p] if p == q else [p, q])

    def visit(v, ex, active):
        if v >= len(vs):
            raise RuntimeError(("survived", vs, ex, a))
        i = vs[v]

        def fill(p, j):
            c = conflict(p, active) if sum(a[p]) else None
            if c:
                return c
            if sum(a[p]) == 2:
                if p % 2:
                    return visit(v + 1, ex, active + [p - 1, p])
                return fill(p + 1, 0)
            if j == 10:
                return leaf("need", p)

            def step(n):
                if n > 0:
                    a[p][j] = n
                    if a[2 * i][j] + a[2 * i + 1][j] > A[i][j]:
                        a[p][j] = 0
                        return leaf("port", i, j)
                c = conflict(p, active)
                if c:
                    a[p][j] = 0
                    return c
                if sum(a[p]) == 2:
                    res = fill(p, j + 1)
                    a[p][j] = 0
                    return res
                x = fill(p, j + 1)
                y = step(n + 1)
                a[p][j] = 0
                return node(arm(p, j), n, x, y)

            return step(0)

        return node(
            special(i),
            0,
            fill(2 * i, 0),
            leaf("except", i, ex) if ex is not None else visit(v + 1, i, active),
        )

    return visit(0, None, [])


def adjacency(d):
    """Fill the upper triangle. Diagonal entries count loops once."""

    A = [[0] * 10 for _ in V]
    left = list(d)
    # Subsets through size four suffice for pruning whole vertices.
    caps = {}
    for k in range(1, 5):
        for s in combinations(V, k):
            volume = sum(d[i] for i in s)
            if volume <= 23:
                caps[s] = 0 if volume < 8 else max(1, (volume - 9) // 2)
    aff = {
        (i, j): [s for s in caps if i in s and j in s] for i in V for j in range(i, 10)
    }

    def visit(i, j):
        if i == 10:
            return split_vertices(d, A)
        if j == 10:
            return leaf("row", i) if left[i] else visit(i + 1, i + 1)

        def step():
            n = A[i][j]

            def high():
                if left[i] < 1 + (i == j):
                    return leaf("row", i)
                if left[j] < 1:
                    return leaf("row", j)
                if (
                    j > i + 1
                    and d[j] == d[j - 1]
                    and A[j][:i] == A[j - 1][:i]
                    and A[i][j] == A[i][j - 1]
                ):
                    return leaf("sort", i, j)
                ss = aff[i, j]
                for s in ss:
                    if caps[s] == 0:
                        return cut(s)
                for s in ss:
                    caps[s] -= 1
                left[i] -= 1
                left[j] -= 1
                A[i][j] += 1
                if i != j:
                    A[j][i] += 1
                y = step()
                A[i][j] -= 1
                if i != j:
                    A[j][i] -= 1
                left[i] += 1
                left[j] += 1
                for s in ss:
                    caps[s] += 1
                return y

            return node(edge(i, j), n, visit(i, j + 1), high())

        return step()

    return visit(0, 0)


def degrees(d, t, c):
    i = len(d)
    if i == 10:
        if t < 46:
            return leaf("budget")
        stats["sequences"] += 1
        return adjacency(d)
    start = d[-1] if d else 2

    def choose(k):
        if t + k * (10 - i) > 46:
            return leaf("large", i)
        x = (
            leaf("cheap")
            if c + price(k) > 7
            else degrees(d + (k,), t + k, c + price(k))
        )
        return node(i, k, x, choose(k + 1))

    return node(i, start - 1, leaf("order", i), choose(start))


def size(t):
    if isinstance(t[0], str):
        return 1
    return size(t[2]) + size(t[3])


tags = [
    "",
    "order",
    "large",
    "budget",
    "cheap",
    "row",
    "sort",
    "port",
    "need",
    "except",
    "cut",
]


def encode(t):
    """Pack a tree into the 32-bit preorder instructions from Check.lean."""
    if isinstance(t[0], str):
        k = tags.index(t[0])
        if k == 10:
            z, p = t[1:]
            return [
                k
                + 16 * sum(1 << i for i in z)
                + sum((i + 1) << (14 + 5 * j) for j, i in enumerate(p))
            ]
        return [k + sum(i << (4 + 5 * j) for j, i in enumerate(t[1:]))]
    i, m, a, b = t
    left = encode(a)
    assert len(left) < 8192 and 0 <= m < 63 and i < 512
    return [(i << 4) + (m << 13) + (len(left) << 19), *left, *encode(b)]


def setval(x, i, d):
    assert 0 <= d < 64
    k = 64**i
    return x % k + k * (d + 64 * (x // k // 64))


def hexlit(t):
    return "0x" + "".join(f"{x:08x}" for x in reversed(encode(t)))


MAX = 530


def short(n):
    return hex(n) if n else "0"


def compact(t, a, b, depth=0):
    global count
    # Keep reduction depth and the size of individual proof terms bounded.
    if depth >= 7:
        return compact(t, a, b)
    if size(t) > MAX:
        i, m, x, y = t
        L = compact(x, a, setval(b, i, 63 - m), depth + 1)
        R = compact(y, setval(a, i, m + 1), b, depth + 1)
        term = f"branch {i} {m} (by decide) {L} {R}"
    else:
        term = f"sound 256 _ _ {hexlit(t)} (by decide +kernel)"
    if depth:
        return f"({term})"
    name = f"cert{count}"
    print(f"private theorem {name} : Blocked {short(a)} {short(b)} :=\n  {term}\n")
    count += 1
    return name


def main():
    global count
    count = 0
    t = degrees((), 0, 0)
    print("""import lower37.Check

/- Generated by lower37/certificate.py. Each numeric proof is checked by
   Bound.Check.sound. The generator is outside the trusted proof. -/
namespace Bound.Check
set_option exponentiation.threshold 512
set_option maxRecDepth 8192
set_option maxHeartbeats 100000000
""")
    root = compact(t, 0, 0)
    print(f"""theorem impossible (x : Values) (h : Model x) : False := by
  apply {root} x h
  intro i
  simp [get,high,h.cap i]

end Bound.Check
#print axioms Bound.Check.impossible""")
    print(
        f"{stats['sequences']} degree sequences, {stats['graph']} complete graphs, "
        f"{size(t):,} leaves, {count} proof blocks.",
        file=sys.stderr,
    )


if __name__ == "__main__":
    main()
