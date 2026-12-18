// Search all two-qubit symplectic actions on a splice in a directed CNOT list.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
using namespace std;
namespace {
// The output X and Z parts of an unsigned stabilizer are respectively
// a cyclic dual word and a cyclic codeword. Index all nonidentity labels
// by the union of their supports. This is invariant under final local gates.
using U = unsigned;
struct Gate {
  int a, b;
};
struct Pauli {
  U x, z;
  U support() const { return x | z; }
  Pauli operator^(Pauli p) const { return {x ^ p.x, z ^ p.z}; }
  U different(Pauli p) const { return (x & p.z) ^ (z & p.x); }
};
constexpr int N = 1 << 23;
U X[2048], Z[4096], head[N], linkTo[N], countAt[N];
int first(U x) { return __builtin_ctz(x); }
U bit(int i) { return 1u << i; }
Pauli label(int k) { return {X[k & 2047], Z[k >> 11]}; }
void setup() {
  for (U k = 0; k < 2048; k++) {
    U w = k;
    for (int i = 0; i < 12; i++)
      w |= __builtin_parity(w & (3189 << i)) << (11 + i);
    X[k] = w;
  }
  for (U k = 0; k < 4096; k++)
    for (int i = 0; i < 12; i++)
      if (k >> i & 1)
        Z[k] ^= 3189 << i;
  for (U t = 1; t < N; t++) {
    U m = label(t).support();
    linkTo[t] = head[m];
    head[m] = t;
    countAt[m]++;
  }
}
// A 4-bit label stores the X coefficients in its low bits and the Z
// coefficients in its high bits. Enumerate all symplectic bases.
int pairing(int x, int y) {
  return __builtin_parity((x & (y >> 2)) ^ (y & (x >> 2)));
}
struct Action {
  unsigned char delta[16];
};
Action symp[720];
void setupActions() {
  int n = 0;
  for (int a = 1; a < 16; a++)
    for (int b = 1; b < 16; b++)
      if (a != b && !pairing(a, b))
        for (int c = 1; c < 16; c++)
          if (pairing(a, c) && !pairing(b, c))
            for (int d = 1; d < 16; d++)
              if (!pairing(a, d) && pairing(b, d) && !pairing(c, d)) {
                if (n >= 720)
                  throw runtime_error("Too many actions");
                for (int t = 0; t < 16; t++)
                  symp[n].delta[t] = t ^ (t & 1 ? a : 0) ^ (t & 2 ? b : 0) ^
                                     (t & 4 ? c : 0) ^ (t & 8 ? d : 0);
                ++n;
              }
  if (n != 720)
    throw runtime_error("Missing actions");
}
int lineNumber, cut, omitted0, omitted1;
Gate original[43], g[43];
Pauli basis[23][4], before[23], after[23];
U order[23];
long long tests = 0, impact = 0, feasible = 0, dfsCount = 0, solutions = 0;
// Select one initial Pauli axis per input wire, then a target stabilizer
// with the same support for each resulting generator. On every wire, the
// two axes must agree on which nonzero symbols coincide. This is necessary
// for a single local Clifford frame to serve all 23 generators.
bool assign(int d) {
  dfsCount++;
  if (d == 23)
    return true;
  int i = order[d] & 31;
  for (int t = 1; t <= 3; t++) {
    auto v = basis[i][t];
    U mask[23];
    for (int j = 0; j < d; j++)
      mask[j] = v.different(before[order[j] & 31]);
    for (U u = head[v.support()]; u; u = linkTo[u]) {
      auto w = label(u);
      bool ok = true;
      for (int j = 0; j < d; j++)
        if (w.different(after[order[j] & 31]) != mask[j]) {
          ok = false;
          break;
        }
      if (ok) {
        before[i] = v;
        after[i] = w;
        if (assign(d + 1))
          return true;
      }
    }
  }
  return false;
}
struct Map {
  U x[23], z[23];
};
Map path[44];
Pauli base[23], delta[16];
U idx[23], idz[23];
struct Filter {
  U x, z, m, a, b;
};
// At an insertion between the prefix p and suffix s, a Clifford changes only
// four bits per generator. Propagate the difference through s just once
// for each of the sixteen possible differences. A candidate fails as soon
// as one generator has no possible image for any choice of initial axis.
bool test(U bad, int i, int j, Map &p, Map &s, bool plain) {
  U touch = p.x[i] | p.z[i] | p.x[j] | p.z[j];
  if (bad & ~touch)
    return false;
  ++impact;
  delta[0] = {};
  delta[1] = {s.x[i], 0};
  delta[2] = {s.x[j], 0};
  delta[4] = {0, s.z[i]};
  delta[8] = {0, s.z[j]};
  for (int h = 3; h < 16; h++)
    if (h & (h - 1))
      delta[h] = delta[h & (h - 1)] ^ delta[h & -h];
  Filter f[23];
  int ct = 0;
  auto add = [&](U y) {
    int k = first(y);
    U a = idx[k] = !!(p.x[i] & y) + 2 * !!(p.x[j] & y);
    U b = idz[k] = 4 * !!(p.z[i] & y) + 8 * !!(p.z[j] & y);
    U x = 0, z = 0, m = 0;
    for (int d = 0; d < 16; d++) {
      Pauli D = delta[d];
      if (countAt[(base[k].x ^ D.x) | D.z])
        x |= bit(d);
      if (countAt[(base[k].z ^ D.z) | D.x])
        z |= bit(d);
      if (countAt[(base[k] ^ D).support()])
        m |= bit(d);
    }
    if (!((a ? x : x & 1) | (b ? z : z & 1) | (a || b ? m : m & 1)))
      return false;
    f[ct++] = {x, z, m, a, b};
    return true;
  };
  for (U h = bad; h; h &= h - 1)
    if (!add(h & -h))
      return false;
  // Evaluate the most constrained generators first.

  for (U h = touch & ~bad; h; h &= h - 1)
    if (!add(h & -h))
      return false;

  for (int r = 0; r < (plain ? 1 : 720); r++) {
    auto &A = symp[r];
    bool ok = true;
    for (int k = 0; k < ct; ++k) {
      auto h = f[k];
      if ((h.x & bit(A.delta[h.a])) || (h.z & bit(A.delta[h.b])) ||
          (h.m & bit(A.delta[h.a ^ h.b])))
        continue;
      ok = false;
      break;
    }
    if (!ok)
      continue;
    ++feasible;
    for (int k = 0; k < 23; k++) {
      U a = touch & bit(k) ? idx[k] : 0, b = touch & bit(k) ? idz[k] : 0;
      basis[k][1] = Pauli{base[k].x, 0} ^ delta[A.delta[a]];
      basis[k][2] = Pauli{0, base[k].z} ^ delta[A.delta[b]];
      basis[k][3] = basis[k][1] ^ basis[k][2];
      U width = 0;
      for (int t = 1; t <= 3; t++)
        width += countAt[basis[k][t].support()];
      order[k] = (width << 5) + k;
    }
    sort(order, order + 23);
    if (assign(0)) {
      ++solutions;
      printf("MATCH schedule %d omissions %d %d before gate %d on %d %d action "
             "%d\n",
             lineNumber, omitted0, omitted1, cut, i, j, r);
      for (int h = 0; h < 23; h++)
        printf("%u %u -> %u %u\n", before[h].x, before[h].z, after[h].x,
               after[h].z);
      return true;
    }
  }
  return false;
}
// Columns of path[k] are the values at cut k of all input X generators
// and all input Z generators. suffix.x and suffix.z propagate the effect
// of a Pauli on one wire of that cut to the output.
bool scan(int n, bool plain) {
  ++tests;
  Map suffix;
  for (int k = 0; k < 23; k++) {
    suffix.x[k] = suffix.z[k] = path[0].x[k] = path[0].z[k] = bit(k);
    base[k] = {};
  }
  for (int k = 0; k < n; k++) {
    auto e = g[k];
    path[k + 1] = path[k];
    path[k + 1].x[e.b] ^= path[k].x[e.a];
    path[k + 1].z[e.a] ^= path[k].z[e.b];
  }
  for (int j = 0; j < 23; j++) {
    for (U v = path[n].x[j]; v; v &= v - 1)
      base[first(v)].x |= bit(j);
    for (U v = path[n].z[j]; v; v &= v - 1)
      base[first(v)].z |= bit(j);
  }
  U bad = 0;
  for (int k = 0; k < 23; k++) {
    auto v = base[k];
    if (!countAt[v.x] && !countAt[v.z] && !countAt[v.support()])
      bad |= bit(k);
  }
  if (plain) {
    cut = n;
    return !bad && test(0, 0, 1, path[n], suffix, true);
  }
  for (cut = n; cut >= 0; --cut) {
    if (cut == n) {
      for (int i = 0; i < 23; ++i)
        for (int j = 0; j < i; ++j)
          if (test(bad, i, j, path[n], suffix, false))
            return true;
    } else {
      auto e = g[cut];
      suffix.x[e.a] ^= suffix.x[e.b];
      suffix.z[e.b] ^= suffix.z[e.a];
      // Move the inserted operation rightward across disjoint gates.
      for (int j = 0; j < 23; j++) {
        if (j != e.a && test(bad, e.a, j, path[cut], suffix, false))
          return true;
        if (j != e.b && j != e.a && test(bad, e.b, j, path[cut], suffix, false))
          return true;
      }
    }
  }
  return false;
}
} // namespace

int main(int argc, char **argv) {
  setup();
  setupActions();
  bool control = argc == 2 && string(argv[1]) == "control";
  if (argc > 1 && !control)
    throw runtime_error("Expected no arguments or control");
  string line;
  while (getline(cin, line)) {
    lineNumber++;
    istringstream row(line);
    U plus = 0;
    for (int i = 0; i < 11; i++) {
      int h;
      if (!(row >> h) || h < 0 || h >= 23 || (plus & bit(h)))
        throw runtime_error("Invalid Hadamard list");
      plus |= bit(h);
    }
    for (auto &e : original)
      if (!(row >> e.a >> e.b) || e.a == e.b || min(e.a, e.b) < 0 ||
          max(e.a, e.b) >= 23)
        throw runtime_error("Invalid CNOT");
    string extra;
    if (row >> extra)
      throw runtime_error("Unexpected data after CNOTs");
    // The inverse images of the eleven independent dual generators must
    // all lie on the eleven initial plus wires. Both spaces have rank 11.
    for (int l = 0; l < 11; l++) {
      U w = X[bit(l)];
      for (int k = 42; k >= 0; k--) {
        auto e = original[k];
        if (w & bit(e.a))
          w ^= bit(e.b);
      }
      if (w & ~plus)
        throw runtime_error("Source circuit fails the cyclic code check");
    }
    for (int i = 0; i < 43; i++)
      for (int j = -1; j < (control ? 0 : i); j++) {
        omitted0 = i;
        omitted1 = j;
        int n = 0;
        for (int k = 0; k < 43; k++)
          if (k != i && k != j)
            g[n++] = original[k];
        if (scan(n, j < 0 && !control))
          return 0;
      }
  }
  if (!lineNumber || !cin.eof())
    throw runtime_error("Missing or unreadable input");
  if (control)
    throw runtime_error("Control run did not recover a witness");
  cout << lineNumber << " starting circuits passed the cyclic code check.\n"
       << tests << " deletion choices tested.\n"
       << impact
       << " positions and wire pairs passed the initial support filter.\n"
       << feasible << " cases passed the individual generator tests.\n"
       << dfsCount
       << " nodes visited while checking simultaneous generator images.\n"
       << solutions << " consistent assignments found in this family.\n";
}
