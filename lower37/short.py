"""Check the ten-vertex argument in SHORT.md using only Python integers."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement

if __package__:
    from .run import code_checks, require
else:
    from run import code_checks, require

V = range(10)


# In lexicographic order of (weight, profile), one tuple per weight.
# fmt: off
PRICES = (
    (0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,6,1,1,1,1,2,6,4,4,6,5,6,6,6,6,6,6,6,9,7,7,9,11,11,12,20,20,20),
    (0,0,0,0,0,0,0,0,0,1,1,2,10,10,10),
    (0,0,0),
)
# fmt: on


@lru_cache(None)
def combine(p, q):
    return tuple(max(p[i] + q[j - i] for i in range(j + 1)) for j in range(6))


def price_table():
    prices = {}
    for w in range(3):
        profiles = [
            (0, *q)
            for q in combinations_with_replacement(range(4 - w), 5)
            if q[2] + w <= 2
        ]
        require(len(profiles) == len(PRICES[w]), "incomplete price list")
        for p, value in zip(profiles, PRICES[w]):
            prices[w, p] = value
    return prices


def check_charge():
    prices = price_table()
    for (w, p), value in prices.items():
        for (v, q), upper in prices.items():
            if w == v and all(a <= b for a, b in zip(p, q)):
                require(value <= upper, "nonmonotone price")
    count = 0
    for arms in combinations_with_replacement(prices, 3):
        w, p = zip(*arms)
        d = sum(w)
        best = combine(combine(p[0], p[1]), p[2])
        if d + best[2] > 3 or d + best[5] > 4:
            continue
        lhs = 16 * d + 9 * w.count(2) + 12 * int(all(w)) + sum(prices[x] for x in arms)
        rhs = 30
        for i in range(3):
            rest = combine(p[i - 1], p[i - 2])
            out = (0,) + tuple(max(0, d - w[i] - 1 + z) for z in rest[:5])
            rhs += prices[w[i], out]
        require(lhs <= rhs, f"Invalid inequality for {arms}")
        count += 1
    require((len(prices), count) == (64, 28418), "unexpected record or triple count")
    print(f"{len(prices)} arm records, {count:,} admissible unordered triples checked.")


def sequences():
    # Three units for a degree-two vertex and two for a degree-three vertex.
    for a in range(3):
        for b in range((7 - 3 * a) // 2 + 1):
            k = 10 - a - b
            total = 46 - 2 * a - 3 * b
            for rest in combinations_with_replacement(
                range(4, total - 4 * (k - 1) + 1), k
            ):
                if sum(rest) == total:
                    yield (2,) * a + (3,) * b + rest


def graphs(d):
    # For degree sum D <= 23, the number of internal edges is at most
    # 0 for D < 8, 1 for 8 <= D <= 12, and floor((D - 9)/2) otherwise.
    left = {}
    for s in range(1, 1024):
        total = sum(d[i] for i in V if s >> i & 1)
        if total <= 23:
            left[s] = 0 if total < 8 else max(1, (total - 9) // 2)
    affected = {
        (i, j): [s for s in left if s >> i & 1 and s >> j & 1]
        for i in V
        for j in range(i, 10)
    }
    degree = [0] * 10
    adj = [[0] * 10 for _ in V]

    def visit(i, start):
        if i == 10:
            yield tuple(tuple(row) for row in adj)
            return
        if degree[i] == d[i]:
            yield from visit(i + 1, i + 1)
            return
        for j in range(start, 10):
            if degree[j] + 1 + (i == j) > d[j]:
                continue
            # Interchangeable later vertices may be ordered by decreasing
            # multiplicity in row i. Diagonals count each loop twice.
            if (
                j > i + 1
                and d[j] == d[j - 1]
                and adj[j][:i] == adj[j - 1][:i]
                and adj[i][j] == adj[i][j - 1]
            ):
                continue
            sets = affected[i, j]
            if any(left[s] == 0 for s in sets):
                continue
            for s in sets:
                left[s] -= 1
            degree[i] += 1
            degree[j] += 1
            adj[i][j] += 1
            adj[j][i] += 1
            yield from visit(i, j)
            adj[i][j] -= 1
            adj[j][i] -= 1
            degree[i] -= 1
            degree[j] -= 1
            for s in sets:
                left[s] += 1

    yield from visit(0, 0)


def can_split(g, i):
    # The two ends of a longest path in a trivalent tree must each
    # carry two ports. Skip the test for loops, which only weakens it.
    ports = [j for j in V for _ in range(g[i][j])]
    if len(ports) < 4 or i in ports:
        return True
    subsets = []
    for s in range(1024):
        if s >> i & 1:
            continue
        v = [j for j in V if s >> j & 1]
        inside = sum(g[j][k] for j in v for k in v) // 2
        boundary = sum(sum(g[j]) for j in v) - 2 * inside
        subsets.append((s, inside, boundary))
    possible = []
    for a, b in combinations(range(len(ports)), 2):
        for s, inside, boundary in subsets:
            hits = (s >> ports[a] & 1) + (s >> ports[b] & 1)
            # Adding the chosen end also cuts one unweighted tree edge.
            if 3 <= inside + hits <= 7 and boundary + 3 - 2 * hits <= 8:
                break
        else:
            if any(a not in pair and b not in pair for pair in possible):
                return True
            possible.append((a, b))
    return False


def shared_columns(g):
    """Two leaves in different trees rule out the last graph."""
    d = tuple(map(sum, g))
    for cols in combinations([i for i in V if d[i] == 5], 4):
        for z in [i for i in V if d[i] == 3]:
            rows = [i for i in V if i not in cols and i != z]
            if not all(g[i][j] == 1 for i in rows for j in cols):
                continue
            if not all(g[i][z] <= 1 and d[i] == 4 + g[i][z] for i in rows):
                continue
            if sum(g[i][z] for i in rows) != 3:
                continue

            # A pair (z, column) on a tree row would let us select its
            # leaf, z, that column and another row adjacent to z.
            # Two of the four internal edges come from the selected leaf.
            for i in rows:
                if g[i][z]:
                    j = next(t for t in rows if t != i and g[t][z])
                    for c in cols:
                        volume = 3 + d[z] + d[j] + d[c]
                        internal = 2 + g[j][z] + g[j][c]
                        require(
                            internal >= 3 and volume - 2 * internal <= 8,
                            "failed one-leaf cut",
                        )
            # Four or more tree rows each need two disjoint pairs.
            # A repeated column pair must come from two different trees.
            pairs = list(combinations(cols, 2))
            require(2 * (len(rows) - 1) > len(pairs), "no repeated pair")
            for a, b in pairs:
                volume = 6 + d[a] + d[b]
                internal = 4 + g[a][b]
                require(
                    internal >= 4 and volume - 2 * internal <= 8, "failed two-leaf cut"
                )
            return rows, cols, z
    return None


def graph_checks():
    seqs = count = excluded = 0
    for d in sequences():
        seqs += 1
        for g in graphs(d):
            require(tuple(map(sum, g)) == d, "degree mismatch")
            count += 1
            if sum(not can_split(g, i) for i in V) >= 2:
                excluded += 1
                continue
            witness = shared_columns(g)
            require(witness is not None, f"Unresolved graph {g}")
            print(f"Remaining degrees {d}. Rows, columns and extra vertex {witness}.")
    require((seqs, count, excluded) == (205, 43, 42), "unexpected graph counts")
    print(
        f"{seqs} degree sequences, {count} graphs, {excluded} excluded by one-leaf cuts."
    )
    print(f"{count - excluded} remaining case excluded by two-leaf cuts.")


if __name__ == "__main__":
    code_checks()
    check_charge()
    graph_checks()
