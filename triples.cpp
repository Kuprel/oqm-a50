// A50. Test the ternary relation rank condition for up to five auxiliary
// triples. See README.md for the mathematical argument. No node, time or memory
// cutoffs. This independent computer search is not used by any Lean theorem.
#include <algorithm>
#include <array>
#include <cstdint>
#include <set>
#include <stdexcept>
#ifdef NDEBUG
#error "This enumeration requires assertions"
#endif
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <vector>
using namespace std;
using U = unsigned;
constexpr int Xi[23] = {33,  191, 1028, 12,   1642, 1296, 144, 777,
                        64,  528, 1479, 520,  1074, 1413, 448, 173,
                        875, 70,  736,  1808, 992,  19,   1054};

int low(U x) { return __builtin_ctz(x); }
U bit(int i) { return 1u << i; }
int wt(U x) { return __builtin_popcount(x); }
struct Basis {
  U B[32] = {};
  int rank = 0;
  U red(U x) const {
    U r = 0;
    while (x) {
      U y = B[low(x)];
      if (!y) {
        r |= x & -x;
        x &= x - 1;
      } else
        x ^= y;
    }
    return r;
  }
  bool add(U x) {
    while (x) {
      U &y = B[low(x)];
      if (!y) {
        y = x;
        rank++;
        return true;
      }
      x ^= y;
    }
    return false;
  }
};
struct Edge {
  int j;
  U w;
};
struct Node {
  U val[30];
  int h;
  Edge link[20];
  int deg;
};
U forms[2048], pairKey[253];
int pid[2048];
vector<array<int, 2>> edge0[2048];
int keys[22], nk;
Node graph[253];
int maxP, ord[260], selectv[253], stackn[30], countv;

Basis root;
int qtarget, need;
U rel[32];
int baseRows;
struct Bag {
  unsigned char ids[20];
  int n, r;
  U rows[32];
};
vector<Bag> bags;
int pending[270], active[253], locked[253], solutions = 0;
long long connected = 0, recalls = 0, cores = 0, late = 0;

bool done = false;
void init() {
  // X spans the specified cyclic dual. Its columns generate all nonzero
  // labels by sums of one through three distinct columns.
  for (int i = 0; i < 12; i++) {
    int v = 0;
    for (int j = 0; j < 12; j++)
      if (3189 & bit(j))
        v ^= Xi[i + j];
    assert(!v);
  }
  for (int i = 0; i < 23; i++)
    forms[Xi[i]] = bit(i);
  int p = 0;
  for (int i = 0; i < 23; i++)
    for (int j = 0; j < i; j++) {
      int x = Xi[i] ^ Xi[j];
      forms[x] = bit(i) | bit(j);
      pid[x] = p;
      pairKey[p++] = x;
      for (int k = 0; k < j; k++)
        forms[x ^ Xi[k]] = bit(i) | bit(j) | bit(k);
    }
  for (int i = 0; i < 253; i++)
    for (int j = 0; j < i; j++) {
      int x = pairKey[i] ^ pairKey[j];
      if (wt(forms[x]) == 3)
        edge0[x].push_back({i, j});
    }
  for (int i = 1; i < 2048; i++)
    assert(wt(forms[i]) >= 1 && wt(forms[i]) <= 3);
}
// Use low 12 coordinates for cyclic codewords. A pair is eliminated via
// its definition. Triple i is its three outputs plus a new coordinate 12+i.
// Root rows need no pairs. Vertex rows need one. Edges need both endpoints.
void build() {
  root = Basis();
  qtarget = 12 + nk;
  countv = 0;
  done = false;
  for (auto &v : graph) {
    v.deg = v.h = 0;
  }
  for (int i = 0; i < nk; i++) {
    int a = keys[i];
    for (int j = 0; j < i; j++) {
      int b = keys[j], c = a ^ b;
      if (wt(forms[c]) == 1)
        root.add(bit(12 + i) | bit(12 + j) |
                 ((forms[a] ^ forms[b] ^ forms[c]) & 4095));
      else if (wt(forms[c]) == 3)
        for (int k = 0; k < j; k++)
          if (keys[k] == c)
            root.add(bit(12 + i) | bit(12 + j) | bit(12 + k) |
                     ((forms[a] ^ forms[b] ^ forms[c]) & 4095));
    }
  }
  baseRows = root.rank;
  need = qtarget - baseRows - maxP;
  auto ins = [&](int k, U x) {
    Node &v = graph[pid[k]];
    x = root.red(x);
    if (x) {
      assert(v.h < 30);
      v.val[v.h++] = x;
    }
  };
  for (int i = 0; i < nk; i++) {
    int a = keys[i];
    for (int x = 0; x < 23; x++) {
      int y = a ^ Xi[x];
      if (wt(forms[y]) == 2)
        ins(y, bit(12 + i));
    }
    for (int j = 0; j < i; j++) {
      int b = keys[j], c = a ^ b;
      if (wt(forms[c]) == 2)
        ins(c, bit(12 + i) | bit(12 + j) |
                   ((forms[a] ^ forms[b] ^ forms[c]) & 4095));
    }
    for (auto [v, w] : edge0[a]) {
      U x =
          root.red(bit(12 + i) |
                   ((forms[a] ^ forms[pairKey[v]] ^ forms[pairKey[w]]) & 4095));
      if (!x)
        continue;
      assert(graph[v].deg < 20 && graph[w].deg < 20);
      graph[v].link[graph[v].deg++] = {w, x};
      graph[w].link[graph[w].deg++] = {v, x};
    }
  }
  for (auto &v : graph)
    if (v.h > 1) {
      Basis y;
      int q = 0;
      for (int j = 0; j < v.h; j++)
        if (y.add(v.val[j]))
          v.val[q++] = v.val[j];
      v.h = q;
    }
}
int subdegree[253];
// Enumerate connected sets in increasing order of their first vertex.
// A stack of candidates remembers siblings already passed, which cannot
// be rediscovered below this call. leaves counts vertices with <2 rows.
void enumerate(int x, int n, int start, int end, Basis b, int leaves,
               int rankold) {
  ++connected;
  Node &v = graph[x];
  stackn[n] = x;
  int e = n + 1;
  assert(e <= maxP);
  subdegree[x] = v.h;
  int r = rankold;
  for (int j = 0; j < v.h; j++)
    if (b.add(v.val[j]))
      rel[r++] = v.val[j];
  for (int j = 0; j < v.deg; j++) {
    auto [y, w] = v.link[j];
    if (active[y]) {
      ++subdegree[x];
      if (++subdegree[y] == 2)
        --leaves;
      if (b.add(w))
        rel[r++] = w;
    }
  }
  if (subdegree[x] < 2)
    ++leaves;
  if (!leaves && r > e) {
    Bag a{};
    a.n = e;
    a.r = r;
    for (int i = 0; i < e; i++)
      a.ids[i] = stackn[i];
    memcpy(a.rows, rel, sizeof(U) * r);
    bags.push_back(a);
  }
  if (e < maxP) {
    int oldend = end;
    for (int j = 0; j < v.deg; j++) {
      int y = v.link[j].j;
      if (!locked[y] && !active[y] && graph[y].h + graph[y].deg >= 2) {
        pending[end++] = y;
        locked[y] = 1;
      }
    }
    active[x] = true;
    for (int i = start; i < end; ++i)
      enumerate(pending[i], e, i + 1, end, b, leaves, r);
    active[x] = false;
    for (int i = oldend; i < end; i++)
      locked[pending[i]] = false;
  }
  for (int j = 0; j < v.deg; j++) {
    int y = v.link[j].j;
    if (active[y])
      --subdegree[y];
  }
}
// Independent unprojected rank check on every positive result.
int direct_rank() {
  int labels[44] = {}, n = 0;
  for (int x : Xi)
    labels[n++] = x;
  for (int i = 0; i < nk; i++)
    labels[n++] = keys[i];
  for (int i = 0; i < countv; i++)
    labels[n++] = pairKey[ord[i]];
  uint64_t piv[44] = {};
  int r = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++) {
      assert(labels[i] != labels[j]);
      for (int k = 0; k < j; k++)
        if ((labels[i] ^ labels[j] ^ labels[k]) == 0) {
          uint64_t x = (1ull << i) | (1ull << j) | (1ull << k);
          while (x) {
            auto &v = piv[__builtin_ctzll(x)];
            if (!v) {
              v = x;
              r++;
              break;
            }
            x ^= v;
          }
        }
    }
  return r;
}
void hit() {
  assert(countv <= maxP);
  int r = direct_rank();
  assert(r == 12 + nk + countv);
  ++solutions;
  done = true;
  printf("Rank %d. Triples", r);
  for (int i = 0; i < nk; i++)
    printf(" %d", keys[i]);
  printf(". Pairs");
  for (int i = 0; i < countv; i++)
    printf(" %u", pairKey[ord[i]]);
  puts(".");
  fflush(stdout);
}
void take(int x, Basis &b) {
  selectv[x] = 1;
  ord[countv++] = x;
  Node &v = graph[x];
  for (int j = 0; j < v.h; j++)
    b.add(v.val[j]);
  for (int j = 0; j < v.deg; j++)
    if (selectv[v.link[j].j])
      b.add(v.link[j].w);
}
void reset(int n) {
  while (countv > n)
    selectv[ord[--countv]] = 0;
}
// Finish a high-surplus selection. When the rows available one
// vertex at a time do not span, branch on a missing pivot and enumerate
// entire new components containing one of its contributing edges.
void finish(Basis b);
void extend(int x, int start, int end, Basis b, U *maybe, bool yes) {
  if (done)
    return;

  int n = countv;
  auto &v = graph[x];
  if (!yes) {
    for (int j = 0; j < v.deg; j++) {
      auto [y, w] = v.link[j];
      if (active[y] && ((maybe[x] >> j) & 1)) {
        yes = true;
        break;
      }
    }
  }
  take(x, b);
  active[x] = 1;
  if (yes && qtarget - b.rank <= maxP - countv)
    finish(b);
  if (countv < maxP && !done) {
    int oldend = end;
    for (int j = 0; j < v.deg; j++) {
      int y = v.link[j].j;
      if (!locked[y] && !selectv[y]) {
        pending[end++] = y;
        locked[y] = 1;
      }
    }
    for (int i = start; i < end && !done; i++)
      extend(pending[i], i + 1, end, b, maybe, yes);
    for (int i = oldend; i < end; i++)
      locked[pending[i]] = 0;
  }
  active[x] = 0;
  reset(n);
}
void finish(Basis b) {
  if (done)
    return;
  ++late;
  if (b.rank == qtarget) {
    hit();
    return;
  }
  int left = maxP - countv;
  if (left <= 0)
    return;
  Basis all = b;
  for (int i = 0; i < 253; i++)
    if (!selectv[i]) {
      Node &v = graph[i];
      if (!v.deg && !v.h)
        continue;
      for (int j = 0; j < v.h; j++)
        all.add(v.val[j]);
      for (int j = 0; j < v.deg; j++)
        if (selectv[v.link[j].j])
          all.add(v.link[j].w);
    }
  if (all.rank == qtarget && qtarget - b.rank <= left) {

    int base = countv;
    for (int i = 0; i < 253 && b.rank < qtarget; i++)
      if (!selectv[i]) {
        int r = b.rank;
        take(i, b);
        if (b.rank == r)
          reset(countv - 1);
      }
    assert(b.rank == qtarget && countv <= maxP);
    hit();
    reset(base);
    return;
  }
  if (left < 2 || all.rank == qtarget)
    return;
  int best = 1000, pick = 0;
  int hist[32] = {};
  U cover = 0;
  for (int i = 0; i < 253; i++)
    if (!selectv[i]) {
      Node &v = graph[i];
      for (int j = 0; j < v.deg; j++) {
        auto [y, w] = v.link[j];
        if (y < i || selectv[y])
          continue;
        U z = all.red(w);
        if (!z)
          continue;
        cover |= z;
        for (; z; z &= z - 1)
          hist[low(z)]++;
      }
    }
  for (U z = cover; z; z &= z - 1)
    if (hist[low(z)] < best) {
      best = hist[low(z)];
      pick = low(z);
    }
  if (!cover)
    return;
  int savedlock[253], saveda[253], savedp[270];
  memcpy(savedlock, locked, sizeof locked);
  memcpy(saveda, active, sizeof active);
  memcpy(savedp, pending, sizeof pending);
  memset(locked, 0, sizeof locked);
  memset(active, 0, sizeof active);
  U maybe[253] = {};
  for (int i = 0; i < 253; i++)
    if (!selectv[i]) {
      auto &v = graph[i];
      for (int j = 0; j < v.deg; j++)
        if (!selectv[v.link[j].j] && ((all.red(v.link[j].w) >> pick) & 1))
          maybe[i] |= bit(j);
    }
  for (int i = 0; i < 253 && !done; i++)
    if (!selectv[i] && maybe[i]) {
      locked[i] = 1;
      extend(i, 0, 0, b, maybe, false);
    }
  memcpy(locked, savedlock, sizeof locked);
  memcpy(active, saveda, sizeof active);
  memcpy(pending, savedp, sizeof pending);
}
// An optimistic 0/1 knapsack bound ignores intersections and rank losses.
// Components of a minimum-size maximum-surplus subset of a solution
// make strictly positive marginal contributions in any order.
vector<array<int, 21>> tailmax;
void search(int at, Basis b, int surplus) {
  if (done)
    return;
  ++recalls;
  int rem = maxP - countv;

  if (surplus >= need) {
    ++cores;

    finish(b);
    if (done)
      return;
  }
  if (rem == 0)
    return;
  for (int j = at; j < int(bags.size()); ++j) {
    if (surplus + tailmax[j][rem] < need)
      break;
    const Bag &c = bags[j];
    if (c.n > rem || surplus + c.r - c.n + tailmax[j + 1][rem - c.n] < need)
      continue;
    bool ok = true;
    for (int k = 0; k < c.n; k++)
      if (selectv[c.ids[k]]) {
        ok = false;
        break;
      }
    if (!ok)
      continue;
    Basis d = b;
    for (int k = 0; k < c.r; k++)
      d.add(c.rows[k]);
    int delta = d.rank - b.rank - c.n;
    if (delta < 1 || delta + surplus + tailmax[j + 1][rem - c.n] < need)
      continue;
    int old = countv;
    for (int k = 0; k < c.n; k++)
      take(c.ids[k], d);
    search(j + 1, d, d.rank - baseRows - countv);
    reset(old);
    if (done)
      return;
  }
}

void run() {
  build();
  bags.clear();
  memset(locked, 0, sizeof locked);
  for (int i = 0; i < 253; i++) {
    locked[i] = 1;
    if (graph[i].deg + graph[i].h >= 2)
      enumerate(i, 0, 0, 0, Basis{}, 0, 0);
  }

  sort(bags.begin(), bags.end(), [](auto &a, auto &b) {
    int d = (a.r - a.n) * b.n - (b.r - b.n) * a.n;
    return d ? d > 0 : a.n < b.n;
  });
  int len = bags.size();
  tailmax.resize(len + 1);
  tailmax[len].fill(0);
  for (int j = len; j--;) {
    int n = bags[j].n, g = bags[j].r - n;
    for (int i = 0; i <= maxP; i++)
      tailmax[j][i] =
          max(tailmax[j + 1][i], i >= n ? tailmax[j + 1][i - n] + g : 0);
  }
  if (tailmax[0][maxP] < need)
    return;
  search(0, root, 0);
}

namespace orbit {
constexpr int NN = 1771;
using P = array<uint16_t, NN>;
P tr[NN], iv[NN], shift2[NN];
P mul(const P &a, const P &b) {
  P c;
  for (int i = 0; i < NN; i++)
    c[i] = a[b[i]];
  return c;
}
P invp(const P &a) {
  P v;
  for (int i = 0; i < NN; i++)
    v[a[i]] = i;
  return v;
}
int rep[NN], deg[NN], seen[NN];
P gen[2], identity;
vector<P> stab;
vector<int> sub[NN];
int X3[NN];
// Construct the induced action on labels and check linearity directly.
void generators() {
  int tid[2048] = {}, n = 0;
  for (int i = 1; i < 2048; i++)
    if (wt(forms[i]) == 3) {
      tid[i] = n;
      X3[n++] = i;
    }
  assert(n == NN);
  constexpr int f[23] = {0, 3, 2,  1,  4,  5,  6,  12, 13, 22, 10, 11,
                         7, 8, 17, 18, 21, 14, 15, 20, 19, 16, 9};
  for (int j = 0; j < 2; j++) {
    int a[2048] = {};
    bool occupied[2048] = {};
    for (int i = 0; i < 2048; i++) {
      for (U z = forms[i]; z; z &= z - 1) {
        int k = low(z);
        a[i] ^= Xi[j ? (k + 1) % 23 : f[k]];
      }
      assert(!occupied[a[i]]);
      occupied[a[i]] = true;
    }
    for (int i = 0; i < 2048; i++)
      for (int k = 0; k < 11; k++)
        assert(a[i ^ bit(k)] == (a[i] ^ a[bit(k)]));
    for (int i = 0; i < NN; i++) {
      assert(wt(forms[a[X3[i]]]) == 3);
      gen[j][i] = tid[a[X3[i]]];
    }
  }
}
int minmap[NN][NN];
vector<int> datarep;
void init() {
  generators();
  // tr[x] sends triple zero to x. Every group element factors as tr[x]
  // followed on the right by an element of the stabilizer of zero.
  for (int i = 0; i < NN; i++)
    identity[i] = i;
  vector<int> todo = {0};
  seen[0] = 1;
  tr[0] = identity;
  for (int v = 0; v < int(todo.size()); v++)
    for (auto &g : gen) {
      int x = todo[v], y = g[x];
      if (!seen[y]) {
        tr[y] = mul(g, tr[x]);
        seen[y] = 1;
        todo.push_back(y);
      }
    }
  assert(todo.size() == NN);
  for (int i = 0; i < NN; i++)
    iv[i] = invp(tr[i]);
  set<P> known;
  known.insert(identity);
  stab.push_back(identity);
  vector<P> S;
  for (int x = 0; x < NN; x++)
    for (auto &g : gen) {
      int y = g[x];
      auto m = mul(iv[y], mul(g, tr[x]));
      if (known.count(m))
        continue;
      S.push_back(m);
      for (int j = 0; j < int(stab.size()); j++)
        for (auto &z : S) {
          auto p = mul(z, stab[j]);
          if (known.insert(p).second)
            stab.push_back(p);
        }
    }

  assert(stab.size() == 5760);
  for (int i = 1; i < NN; i++)
    if (!rep[i]) {
      datarep.push_back(i);
      for (int j = 0; j < int(stab.size()); j++) {
        int k = stab[j][i];
        if (k == i)
          sub[i].push_back(j);
        if (!rep[k]) {
          rep[k] = i;
          shift2[k] = invp(stab[j]);
          deg[i]++;
        }
      }
      assert(deg[i] * sub[i].size() == 5760);
      for (int j = 0; j < NN; j++) {
        int x = j;
        for (int z : sub[i])
          x = min<int>(x, stab[z][j]);
        minmap[i][j] = x;
      }
    }
}
int value[7];
long long num[8], weights[8];
// Any image tying or beating this sorted set must start with 0 and
// a second point no larger than b. Try every ordered choice of their
// preimages, then every element of the two-point stabilizer. Count ties.
int check(int n) {
  int b = value[1], c = value[2], d = value[3], e = value[4], aut = 0;
  for (int i = 0; i < n; i++) {
    auto &a = iv[value[i]];
    for (int j = 0; j < n; j++)
      if (j != i) {
        int v = a[value[j]];
        if (rep[v] < b)
          return 0;
        if (rep[v] != b)
          continue;
        if (n == 2) {
          aut += sub[b].size();
          continue;
        }
        auto &m = shift2[v];
        int f[4], idx = 0;
        int vmin = NN;
        for (int k = 0; k < n; k++)
          if (k != i && k != j) {
            int x = m[a[value[k]]];
            if (minmap[b][x] < c)
              return 0;
            vmin = min(vmin, minmap[b][x]);
            f[idx++] = x;
          }
        if (vmin > c)
          continue;
        for (int z : sub[b]) {
          auto &p = stab[z];
          int h = p[f[0]];
          if (n == 3) {
            aut += h == c;
            continue;
          }
          int u = p[f[1]], w = n == 5 ? p[f[2]] : NN;
          if (h != c && u != c && w != c)
            continue;
          if (u == c)
            swap(h, u);
          if (w == c)
            swap(h, w);
          if (u > w)
            swap(u, w);
          if (u < d || (n == 5 && u == d && w < e))
            return 0;
          if (u == d && (n == 4 || w == e))
            aut++;
        }
      }
  }
  assert(aut > 0);
  return aut;
}
long long order;
void grow(int n) {
  int a = n == 1 ? int(stab.size()) : check(n);
  if (!a)
    return;
  assert(order % a == 0);
  num[n]++;
  weights[n] += order / a;
  nk = n;
  maxP = 18 - n;
  for (int j = 0; j < n; j++)
    keys[j] = X3[value[j]];
  run();
  if (done)
    throw runtime_error("A rank candidate needs checking");
  if (n == 5)
    return;
  // A prefix of a lexicographically minimal set is also minimal.
  if (n == 1) {
    for (int j : datarep) {
      value[1] = j;
      grow(2);
    }
    return;
  }
  for (int v = value[n - 1] + 1; v < NN; v++) {
    if (rep[v] < value[1])
      continue;
    if (n == 2 && minmap[value[1]][v] < v)
      continue;
    if (n >= 3 && minmap[value[1]][v] < value[2])
      continue;
    value[n] = v;
    grow(n + 1);
  }
}

} // namespace orbit
int main() {
  init();
  // Only the triple labels from the six-layer witness are provided.
  // All pair labels must be found by the solver.
  int control[] = {71, 581, 596, 901, 1435, 1581, 1682, 1939, 1984};
  nk = 9;
  maxP = 10;
  copy(control, control + nk, keys);
  puts("Positive control with 19 auxiliary labels.");
  run();
  assert(done && countv == 0 && solutions == 1);
  solutions = 0;
  cores = late = recalls = connected = 0;
  orbit::init();
  orbit::order = orbit::NN * orbit::stab.size();
  printf("Group order %lld. Auxiliary budget 18.\n", orbit::order);
  fflush(stdout);
  nk = 0;
  maxP = 18;
  run();
  assert(!done);
  orbit::grow(1);
  long long r = 1;
  printf("Triples  Representatives  Orbit sum  Expected\n");
  for (int i = 0; i <= 5; i++) {
    if (!i)
      orbit::num[0] = orbit::weights[0] = 1;
    else
      r = r * (orbit::NN + 1 - i) / i;
    printf("%7d %16lld %14lld %14lld\n", i, orbit::num[i], orbit::weights[i],
           r);
    assert(r == orbit::weights[i]);
  }
  printf("Connected sets visited %lld, combinations %lld, surplus tests %lld, "
         "completion calls %lld.\n",
         connected, recalls, cores, late);
  assert(!solutions);
  puts("No full-rank set with at most five triple labels and at most 18 "
       "auxiliary labels.");
}
