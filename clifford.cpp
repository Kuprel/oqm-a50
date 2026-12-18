// Random Clifford walk on backward light cones, with a greedy last step.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <string>
#include <vector>
#ifdef NDEBUG
#error "Validation of starts requires assertions"
#endif
using namespace std;
using U = uint32_t;
uint64_t s0 = 258420301733527ull;
U rn() {
  s0 ^= s0 << 13;
  s0 ^= s0 >> 7;
  s0 ^= s0 << 17;
  return s0 >> 19;
}
int r(U n) { return (uint64_t(rn()) * n) >> 32; }
double u() { return rn() * 0x1p-32; }
// Dual X and Z tableau columns share a 23-bit coordinate system.
// A and B are the axis choices X, Z, X+Z. Keep the chosen column on
// each wire and XOR it into a complement on the other. Different
// complements agree up to local gates. This operation is its own inverse.
struct Pair {
  U a, b;
  U keep(int i) const { return i == 0 ? a : i == 1 ? b : a ^ b; }
  void act(int i, U c) {
    if (i)
      a ^= c;
    if (i != 1)
      b ^= c;
  }
  bool loose() const { return !a || !b || a == b; }
};
struct Gate {
  int i, j, p, q;
};
struct State {
  Pair w[23];
  void step(Gate g) {
    auto &a = w[g.i], &b = w[g.j];
    U x = a.keep(g.p), y = b.keep(g.q);
    a.act(g.p, y);
    b.act(g.q, x);
  }
};
State start;
using Plan = array<Gate, 64>;
vector<Plan> pool;
int t0 = 0;
long long tests = 0;
int budget = 42, best = 99, it;
int hist[64] = {};
unsigned getpar(U x) { return __builtin_parity(x); }
void setup() {
  for (int j = 0; j < 11; j++) {
    U w = 1 << j;
    for (int k = 0; k < 12; k++)
      w |= getpar(w & (3189u << k)) << (11 + k);
    for (int i = 0; i < 23; i++)
      start.w[i].a |= ((w >> i) & 1) << j;
  }
  for (int j = 0; j < 12; j++)
    for (int i = 0; i < 23; i++)
      start.w[i].b |= (((3189u << j) >> i) & 1) << (11 + j);
  int x;
  while (scanf("%d", &x) == 1) {
    for (int j = 1; j < 11; j++)
      if (scanf("%d", &x) != 1)
        abort();
    Plan v{};
    for (int j = 42; j >= 0; j--) {
      auto &g = v[j];
      if (scanf("%d%d", &g.i, &g.j) != 2)
        abort();
      if (g.i < 0 || g.i > 22 || g.j < 0 || g.j > 22 || g.i == g.j)
        abort();
      g.p = 0;
      g.q = 1;
    }
    State b = start;
    for (int i = 0; i < 43; i++)
      b.step(v[i]);
    for (auto &p : b.w)
      assert(p.loose());
    pool.push_back(v);
  }
}
// Linear probing for column duplicates during backward simulation.
struct Table {
  U key;
  int tag, i, a;
};
Table tbl[512];
int turn;
int ix(U x) { return (x * 0x9e3779b9u) >> 23; }

void dump(const Plan &plan, int n) {
  State ss = start;
  printf("Candidate %d\n", n);
  for (int i = 0; i < n; i++) {
    auto g = plan[i];
    ss.step(g);
    printf("%d %d %d %d\n", g.i, g.j, g.p, g.q);
  }
  for (auto w : ss.w)
    assert(w.loose());
  fflush(stdout);
}
double eta, alpha, beta;
int full = 0;
// Once neither idle wires nor matching columns remain, use counts of
// three-column relations for a heuristic. Only an actual reduction to a
// product can report a candidate. Signs still need an exact witness.
double score(Plan &p, int l, bool check = false) {
  ++tests;
  State a = start;
  Plan q;
  for (int i = 0; i < l; i++) {
    auto g = p[i];
    a.step(g);
  }
  int h = l, n, ind[23];
  for (;;) {
    if (turn > 2000000000) {
      fill(tbl, tbl + 512, Table{});
      turn = 0;
    }
    ++turn;
    n = 0;
    bool again = false;
    for (int i = 0; i < 23 && !again; i++) {
      auto x = a.w[i];
      if (x.loose())
        continue;
      ind[n++] = i;
      for (int d = 0; d < 3; d++) {
        U val = x.keep(d);
        int y = ix(val);
        while (tbl[y].tag == turn && tbl[y].key != val)
          y = (y + 1) & 511;
        auto &e = tbl[y];
        if (e.tag != turn) {
          e = {val, turn, i, d};
          continue;
        }
        // Equal nonzero forms on two distinct qubits allow a disentangler.
        Gate g = {e.i, i, e.a, d == 0 ? 1 : 0};
        a.step(g);
        assert(a.w[i].loose());
        assert(h < 64);
        q[h] = g;
        ++h;
        again = true;
        break;
      }
    }
    if (!again)
      break;
  }
  if (!n) {
    if (h < best) {
      best = h;
      fprintf(stderr, "best%d starts%d eval%lld %.2fs\n", best, it, tests,
              (clock() - t0) / double(CLOCKS_PER_SEC));
    }
    if (h <= budget || check) {
      for (int j = 0; j < l; j++)
        q[j] = p[j];
      if (check)
        assert(h <= 43);
      if (h <= budget) {
        dump(q, h);
        exit(0);
      }
    }
    if (h < 64)
      ++hist[h];
    return h;
  }
  int triples = 0;
  U seen = 0;
  if (n <= 18 || full) {
    for (int j = 0; j < n; j++)
      for (int i = 0; i < j; i++) {
        auto x = a.w[ind[i]], y = a.w[ind[j]];
        for (int v = 0; v < 3; v++)
          for (int w = 0; w < 3; w++) {
            U z = x.keep(v) ^ y.keep(w);
            int off = ix(z);
            while (tbl[off].tag == turn && tbl[off].key != z)
              off = (off + 1) & 511;
            if (tbl[off].tag == turn && tbl[off].i > ind[j]) {
              ++triples;
              seen |= (1u << ind[i]) | (1u << ind[j]) | (1u << tbl[off].i);
            }
          }
      }
  }
  return h + n - 1 + eta * n - alpha * min(n, triples) -
         beta * __builtin_popcount(seen);
}
void del(Plan &p, int &l, int i) {
  for (int k = i + 1; k < l; k++)
    p[k - 1] = p[k];
  l--;
}
void insert(Plan &p, int &l, int i, Gate g) {
  for (int k = l; k > i; k--)
    p[k] = p[k - 1];
  p[i] = g;
  l++;
}
int other(int x) {
  int y = r(22);
  return y + (y >= x);
}
void change(Plan &p, int &l, int b, int e, int pro) {
  int i = r(l), j = r(l);
  auto &g = p[i];
  int mode = r(28);
  if (l > b && (mode < 5 || l > e)) {
    del(p, l, i);
    return;
  }
  if (mode < 9 && l < e) {
    int x = r(23), y = other(x);
    if (r(2)) {
      x = p[j].i;
      y = other(x);
    }
    Gate h{x, y, 0, 1};
    if (r(10) < pro) {
      h.p = r(3);
      h.q = r(3);
    }
    insert(p, l, i, h);
    return;
  }
  if (mode < 12) {
    if (r(2))
      g.p = (g.p + 1 + r(2)) % 3;
    else
      g.q = (g.q + 1 + r(2)) % 3;
  } else if (mode < 14) {
    swap(g.p, g.q);
  } else if (mode < 17) {
    g.i = other(g.j);
  } else if (mode < 20) {
    g.j = other(g.i);
  } else if (mode < 23) {
    swap(g, p[j]);
  } else if (mode < 26) {
    auto h = g;
    del(p, l, i);
    insert(p, l, j, h);
  } else {
    int x = r(23), y = other(x);
    if (r(2)) {
      x = p[i].i;
      y = p[j].j;
    }
    if (i > j)
      swap(i, j);
    for (int k = i; k <= j; k++)
      for (int *z : {&p[k].i, &p[k].j}) {
        if (*z == x)
          *z = y;
        else if (*z == y)
          *z = x;
      }
  }
}
namespace grouped {
using Perm = array<int, 23>;
const Perm perms[] = {{0, 3, 2,  1,  4,  5,  6,  12, 13, 22, 10, 11,
                       7, 8, 17, 18, 21, 14, 15, 20, 19, 16, 9},
                      {6,  4,  18, 5,  10, 9,  19, 8, 14, 3,  1, 11,
                       12, 13, 7,  15, 17, 21, 20, 0, 2,  16, 22},
                      {12, 21, 11, 2,  4,  15, 13, 8,  17, 22, 10, 1,
                       14, 0,  6,  18, 16, 9,  19, 20, 5,  3,  7},
                      {16, 12, 15, 20, 18, 21, 2,  1, 6, 9,  0, 5,
                       4,  3,  14, 13, 11, 10, 22, 7, 8, 17, 19}};
int order[4] = {2, 3, 5, 7};
// A block normally applies the same interaction along a permutation
// orbit. Mutations can shorten it, reorder blocks, or insert individual gates.
struct Step {
  Gate v;
  int many;
};
using List = array<Step, 42>;
int z, fs, fc, mode, fixedw[24], otherw[24];
void structure(int k) {
  z = k;
  fc = fs = 0;
  auto p = perms[z];
  for (int i = 0; i < 23; i++)
    if (p[i] == i)
      fixedw[fc++] = i;
    else
      otherw[fs++] = i;
}
Step randomStep() {
  int t = r(12), i, j, m = order[z];
  if (t < 2) {
    i = fixedw[r(fc)];
    do
      j = fixedw[r(fc)];
    while (j == i);
    m = 1;
  } else if (t < 5) {
    i = fixedw[r(fc)];
    j = otherw[r(fs)];
  } else {
    i = otherw[r(fs)];
    do
      j = otherw[r(fs)];
    while (j == i);
  }
  int p = r(2), q = 1 - p;
  if (r(10) < mode) {
    p = r(3);
    q = r(3);
  }
  return {{i, j, p, q}, m};
}
int toPlan(List &a, int l, Plan &g) {
  int h = 0;
  for (int j = 0; j < l; j++) {
    auto e = a[j];
    auto p = e.v;
    for (int k = 0; k < e.many; k++) {
      if (h == 42)
        return 43;
      g[h++] = p;
      p.i = perms[z][p.i];
      p.j = perms[z][p.j];
    }
  }
  return h;
}
int run(char **argv) {
  // Verify the permutations against the cyclic code without assuming
  // anything about their origin.
  for (int k = 0; k < 4; k++) {
    auto p = perms[k];
    auto b = p;
    sort(b.begin(), b.end());
    for (int i = 0; i < 23; ++i) {
      assert(b[i] == i);
      int y = i;
      for (int j = 0; j < order[k]; j++)
        y = p[y];
      assert(y == i);
    }
    for (int j = 0; j < 11; j++) {
      U v = 1u << j, t = 0;
      for (int h = 0; h < 12; h++)
        v |= getpar(v & (3189u << h)) << (11 + h);
      for (int h = 0; h < 23; h++)
        t |= ((v >> h) & 1) << p[h];
      for (int h = 0; h < 12; h++)
        assert(!getpar(t & (3189u << h)));
    }
  }
  printf("Grouped moves. Seed %s. Budget 42.\n", argv[1]);
  s0 *= 1 + strtoull(argv[1], nullptr, 10);
  int runs = atoi(argv[2]), steps = atoi(argv[3]);
  t0 = clock();
  setup();
  for (it = 0; it < runs; it++) {
    structure(r(6) < 4 ? r(2) : r(4));
    mode = r(2) ? r(10) : 0;
    int width = 16 + r(12), wiggle = 1 + r(5);
    eta = .4 + 1.1 * u();
    alpha = eta * (.18 + .83 * u());
    beta = eta * (.04 + u() * .27);
    full = 1;
    List x{};
    int l = 0, t = 0;
    Plan g{};
    while (t < width) {
      x[l] = randomStep();
      t += x[l++].many;
    }
    double f = score(g, toPlan(x, l, g)), scale = (.35 + u() * 1.4) * eta;
    List saved = x;
    double bestval = f;
    int ls = l;
    for (int j = 0; j < steps; j++) {
      List y = x;
      int d = l;
      int i = r(d), h = r(d), k = r(18);
      if (k == 0 && d > 1) {
        y[i] = y[--d];
      } else if (k == 1 && d < 37) {
        y[d++] = randomStep();
        swap(y[d - 1], y[i]);
      } else if (k <= 4) {
        swap(y[i], y[h]);
      } else if (k == 5) {
        auto &a = y[i];
        auto &b = a.v;
        if (r(2))
          b.i = perms[z][b.i];
        else
          b.j = perms[z][b.j];
        if (b.i == b.j)
          continue;
      } else if (k == 6 || k == 7) {
        auto &b = y[i].v;
        if (r(11) < mode) {
          if (r(2))
            b.p = r(3);
          else
            b.q = r(3);
        } else
          swap(b.p, b.q);
      } else if (k == 8 && y[i].many > 1 && r(2))
        y[i].many = 1;
      else {
        y[i] = randomStep();
        if (!r(7))
          y[h] = randomStep();
      }
      int n = toPlan(y, d, g);
      if (n < width - wiggle || n > width + wiggle + 1 || n > 40)
        continue;
      double v = score(g, n);
      double temp = scale * (1. - .96 * (j % 580) / 580.);
      if (v <= f || u() < exp((f - v) / temp)) {
        x = y;
        l = d;
        f = v;
        if (f < bestval) {
          saved = x;
          bestval = f;
          ls = l;
        }
      }
      if (j % 580 == 579 && r(3)) {
        x = saved;
        f = bestval;
        l = ls;
      }
    }
    if (it % 100 == 99)
      fprintf(stderr, "run%d %.2fs eval%lld best%d\n", it + 1,
              (clock() - t0) / 1e6, tests, best);
  }
  printf("%d restarts of %d proposed steps. %lld scores. ", it, steps, tests);
  if (best == 99)
    puts("No reduction to a product state.");
  else
    printf("Best cost %d.\n", best);
  return 0;
}

} // namespace grouped

int main(int argc, char **argv) {
  if (argc == 5 && string(argv[1]) == "--symmetry")
    return grouped::run(argv + 1);
  if (argc != 5) {
    fprintf(stderr,
            "Use clifford SEED RUNS STEPS BUDGET < circuits/starts43.txt\n");
    return 2;
  }
  s0 *= 1 + strtoull(argv[1], nullptr, 10);
  int runs = atoi(argv[2]), steps = atoi(argv[3]);
  budget = atoi(argv[4]);
  t0 = clock();
  setup();
  if (pool.empty() || budget > 43)
    return 2;
  printf("Seed %s. %zu starting circuits. Budget %d.\n", argv[1], pool.size(),
         budget);
  for (it = 0; it < runs; it++) {
    Plan a = pool[r(pool.size())];
    eta = .12 + .85 * u();
    alpha = .04 + eta * u() * .42;
    beta = .03 + u() * .11;
    full = r(7) == 0;
    int pro = r(8);
    int lo = 18 + r(7), hi = lo + 2 + r(11);
    if (r(5) == 0)
      hi = 37 + r(4);
    int l = hi;
    for (int i = 0; i < r(5); i++)
      del(a, l, r(l));
    if (r(6) == 0)
      for (int i = 0; i < 3 + r(6); i++)
        change(a, l, lo, hi, pro);
    if (!it) {
      auto v = pool[0];
      score(v, 43, true);
    }
    double f = score(a, l), g = f, scale = .38 + 1.55 * u();
    Plan saved = a;
    int ls = l;
    for (int k = 0; k < steps; k++) {
      Plan b = a;
      int y = l;
      change(b, y, lo, hi, pro);
      if (!r(6))
        change(b, y, lo, hi, pro);
      if (!r(35))
        for (int h = 0; h < 3; h++)
          change(b, y, lo, hi, pro);
      double d = score(b, y);
      double temp = (scale + .33 * eta) * (1. - .94 * double(k % 330) / 330);
      if (d <= f || u() < exp((f - d) / temp)) {
        a = b;
        l = y;
        f = d;
        if (f < g) {
          g = f;
          saved = a;
          ls = l;
        }
      }
      if (k % 330 == 329 && r(3)) {
        a = saved;
        l = ls;
        f = g;
      }
    }
    if (it % 200 == 199)
      fprintf(stderr, "%d %.2fs %lld moves min%d seen43=%d\n", it + 1,
              (clock() - t0) / double(CLOCKS_PER_SEC), tests, best, hist[43]);
  }
  printf("%d restarts of %d steps. %lld scores including the control. Best "
         "cost %d. Visits at cost 43 including repeats and control %d.\n",
         runs, steps, tests, best, hist[43]);
}
