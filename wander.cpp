// Randomized search for an A50 construction with at most 18 extra labels.
// Each mutation XORs a common shift into a random set of auxiliary labels.
// Scores use binary rank. No failure of this program proves a lower bound.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <stdexcept>
#include <vector>
using namespace std;
namespace {
using Bits = uint64_t;
constexpr int outputs = 23;
constexpr int X[] = {33,  191, 1028, 12,   1642, 1296, 144, 777,
                     64,  528, 1479, 520,  1074, 1413, 448, 173,
                     875, 70,  736,  1808, 992,  19,   1054};
int n = 41;
int goal() { return n - 11; }
int first(Bits b) { return __builtin_ctzll(b); }
int sizeOf(Bits b) { return __builtin_popcountll(b); }
Bits bit(int i) { return Bits(1) << i; }
constexpr Bits boundary = (Bits(1) << outputs) - 1;
mt19937_64 rng;
int pick(int width) { return (uint64_t(uint32_t(rng())) * width) >> 32; }
double uniform() { return double(uint32_t(rng())) * 0x1p-32; }
using Labels = array<int, 42>;
struct Span {
  Bits row[42] = {};
  int rank = 0;
  bool add(Bits v) {
    while (v) {
      auto &b = row[first(v)];
      if (!b) {
        b = v;
        ++rank;
        return true;
      }
      v ^= b;
    }
    return false;
  }
};
struct Circuit {
  Labels val{};
  int position[2048];
  vector<Bits> eq;
  int degree[42];
  int rank = 0;
  Bits hash = 0;
  Circuit() { fill(position, position + 2048, -1); }
  void refresh() {
    Span s;
    eq.clear();
    fill(degree, degree + n, 0);
    for (int i = 0; i < n; i++) {
      int a = val[i];
      if (a <= 0 || a > 2047 || position[a] >= 0)
        throw runtime_error("Non-distinct labels");
      for (int j = 0; j < i; j++) {
        int k = position[a ^ val[j]];
        if (k < 0 || k >= j)
          continue;
        Bits e = bit(i) | bit(j) | bit(k);
        s.add(e);
        eq.push_back(e);
        degree[i]++;
        degree[j]++;
        degree[k]++;
      }
      position[a] = i;
    }
    for (int i = 0; i < n; i++)
      position[val[i]] = -1;
    rank = s.rank;
  }
};
Bits fingerprint[2048], tabu[1 << 20];
double noise[4096];
long long attempts = 0, jumps = 0, trials = 0;
int record = 0;
void report(const Circuit &c) {
  printf("rank %d, %d labels, %zu equations, %lld accepted moves\n", c.rank, n,
         c.eq.size(), jumps);
  for (int j = outputs; j < n; j++)
    printf("%d%c", c.val[j], j == n - 1 ? '\n' : ' ');
  fflush(stdout);
}
void verify(Circuit &c, int expected) {
  c.refresh();
  if (c.rank != expected)
    throw runtime_error("Rank score mismatch");
  if (c.rank > record) {
    record = c.rank;
    report(c);
  }
  if (c.rank == goal())
    exit(0);
}
Bits chooseSet(const Circuit &c, double wide) {
  int x = outputs + pick(n - outputs);
  Bits m = bit(x);
  if (uniform() > wide)
    return m;
  // Grow through shared equations, favoring cuts that keep many intact.
  if (pick(3)) {
    int count = 2 + pick(2 + pick(6));
    for (int j = 1; j < count; j++) {
      Bits reach = 0;
      for (Bits e : c.eq)
        if (sizeOf(e & m) == 1)
          reach |= e & ~m & ~boundary;
      if (!reach || !pick(7))
        reach = (bit(n) - 1) & ~boundary & ~m;
      for (int i = pick(sizeOf(reach)); i; i--)
        reach &= reach - 1;
      m |= reach & -reach;
    }
    return m;
  }
  // Solve a randomly chosen subsystem with a randomly forced bit.
  Span s;
  s.add(m | bit(n));
  int len = int(c.eq.size());
  if (!len)
    return m;
  int a = pick(len);
  for (int i = 0; i < len; i++) {
    if (!pick(6))
      continue;
    Bits e = c.eq[(a + i) % len] & ~boundary;
    while (e && first(e) < n) {
      auto &b = s.row[first(e)];
      if (!b) {
        b = e;
        break;
      }
      e ^= b;
    }
  }
  Bits xvec = bit(n);
  for (int i = n - 1; i >= outputs; i--) {
    if (s.row[i] ? sizeOf(xvec & s.row[i]) % 2 : pick(2))
      xvec |= bit(i);
  }
  return xvec ^ bit(n);
}
struct Params {
  double zero, one, two, output, dense, repeat, temp, wide;
};
struct Entries {
  int tail;
  uint64_t stamp = 0;
  bool invalid;
};
Entries buckets[2048];
uint64_t epoch;
struct Item {
  Bits row, used;
  int next;
};
Item dataRows[12000];
int ids[2048];
bool mutate(Circuit &c, const Params &p, double temp) {
  ++attempts;
  ++epoch;
  Bits m = chooseSet(c, p.wide);
  Span kept;
  int deg[42] = {};
  for (Bits e : c.eq)
    if (!(sizeOf(e & m) & 1)) {
      kept.add(e);
      for (Bits z = e; z; z &= z - 1)
        ++deg[first(z)];
    }
  Bits image[42] = {}, zero = 0, one = 0, two = 0, single = 0, dense = 0;
  // Coordinates in the quotient by the surviving rows.
  for (int i = n - 1; i >= 0; i--) {
    if (!kept.row[i])
      image[i] = bit(i);
    else
      for (Bits z = kept.row[i] ^ bit(i); z; z &= z - 1)
        image[i] ^= image[first(z)];
    if (!deg[i])
      zero |= bit(i);
    else if (deg[i] == 1)
      (i < outputs ? single : one) |= bit(i);
    else if (deg[i] == 2 && i >= outputs)
      two |= bit(i);
    else if (deg[i] >= 4)
      dense |= bit(i);
  }
  int num = 0, ct = 0;
  int a[42], b[42], na = 0, nb = 0;
  for (int i = 0; i < n; i++)
    if (m & bit(i))
      a[na++] = i;
    else
      b[nb++] = i;
  auto forbid = [&](int x) { buckets[x] = {-1, epoch, true}; };
  forbid(0);
  for (int t = 0; t < na; t++) {
    int i = a[t];
    forbid(c.val[i]);
    for (int j = 0; j < nb; j++)
      forbid(c.val[i] ^ c.val[b[j]]);
  }
  // A triple becomes a new relation precisely when it meets the moved
  // set oddly and its old residual is the shift. Bucket these shifts.
  auto consider = [&](int i, int j, int k) {
    int key = c.val[i] ^ c.val[j] ^ c.val[k];
    auto &h = buckets[key];
    if (h.stamp != epoch) {
      h = {-1, epoch, false};
      ids[num++] = key;
    }
    if (h.invalid)
      return;
    dataRows[ct] = {image[i] ^ image[j] ^ image[k], bit(i) | bit(j) | bit(k),
                    h.tail};
    h.tail = ct++;
  };
  for (int i = 0; i < na; i++) {
    for (int j = 0; j < nb; j++)
      for (int k = 0; k < j; k++)
        consider(a[i], b[j], b[k]);
    for (int j = 0; j < i; j++)
      for (int k = 0; k < j; k++)
        consider(a[i], a[j], a[k]);
  }
  double best = -1e8;
  int choice = -1, score = 0;
  Bits piv[42], hash = 0;
  bool force = !pick(29);
  for (int t = 0; t < num; t++) {
    int key = ids[t], rank = kept.rank, rows = 0;
    Bits used = 0, busy = 0;
    for (int h = buckets[key].tail; h >= 0; h = dataRows[h].next) {
      auto &v = dataRows[h];
      used |= v.used;
      rows++;
      Bits z = v.row;
      while (z) {
        int i = first(z);
        if (!(busy & bit(i))) {
          busy |= bit(i);
          piv[i] = z;
          rank++;
          break;
        }
        z ^= piv[i];
      }
    }
    ++trials;
    if (rank < goal() && (!force && rank < c.rank - 2))
      continue;
    if (rank < goal() && rows < 2)
      continue;
    double value =
        rank + p.zero * sizeOf(used & zero) + p.one * sizeOf(used & one) +
        p.two * sizeOf(used & two) + p.output * sizeOf(used & single) -
        p.dense * sizeOf(used & dense) - p.repeat * (rows + kept.rank - rank);
    Bits sig = c.hash;
    for (int i = 0; i < na; i++)
      sig ^= fingerprint[c.val[a[i]]] ^ fingerprint[c.val[a[i]] ^ key];
    if (tabu[sig & 1048575] == sig)
      value -= 1.25;
    if (sig == c.hash)
      continue;
    value += temp * noise[pick(4096)];
    if (value > best || rank == goal()) {
      best = value;
      choice = key;
      score = rank;
      hash = sig;
      if (rank == goal())
        break;
    }
  }
  if (choice < 0)
    return false;
  if (score < c.rank && !force &&
      uniform() > exp((score - c.rank) / (.19 + 2 * temp)))
    return false;
  for (int i = 0; i < na; i++)
    c.val[a[i]] ^= choice;
  c.hash = hash;
  tabu[hash & 1048575] = hash;
  ++jumps;
  verify(c, score);
  return true;
}
void start(Circuit &c, const vector<Labels> &pool) {
  copy(X, X + 23, c.val.begin());
  if (!pool.empty() && pick(3)) {
    c.val = pool[pick(int(pool.size()))];
  } else {
    for (int i = outputs; i < n; i++) {
      int x;
      do {
        x = pick(5) ? c.val[pick(i)] ^ c.val[pick(i)] : pick(2047) + 1;
      } while (!x ||
               find(c.val.begin(), c.val.begin() + i, x) != c.val.begin() + i);
      c.val[i] = x;
    }
  }
  c.hash = 0;
  for (int j = outputs; j < n; j++)
    c.hash ^= fingerprint[c.val[j]];
  c.refresh();
}
} // namespace
int main(int argc, char **argv) {
  if (argc < 3) {
    fprintf(stderr,
            "Usage: wander SEED RESTARTS [41|42] < optional-label-sets.txt\n");
    return 2;
  }
  auto seed = strtoull(argv[1], nullptr, 10);
  rng.seed(seed);
  int restarts = atoi(argv[2]);
  if (argc > 3)
    n = atoi(argv[3]);
  if ((n != 41 && n != 42) || restarts < 1)
    return 2;
  for (auto &x : fingerprint)
    x = rng();
  for (int i = 0; i < 4096; i++)
    noise[i] = -log(-log((i + .5) / 4096.));
  vector<Labels> pool;
  Labels a{};
  copy(X, X + 23, a.begin());
  while (scanf("%d", &a[23]) == 1) {
    for (int j = 24; j < n; j++)
      if (scanf("%d", &a[j]) != 1)
        return 2;
    pool.push_back(a);
  }
  size_t seeds = pool.size();
  Circuit c;
  for (int k = 0; k < restarts; k++) {
    start(c, pool);
    if (c.rank == goal()) {
      report(c);
      return 0;
    }
    Params p = {.25 + .35 * uniform(),  .02 + .24 * uniform(),
                .03 + .14 * uniform(),  .16 * uniform(),
                .15 * uniform(),        .1 + .49 * uniform(),
                .045 + .12 * uniform(), .07 + .24 * uniform()};
    int len = 280 + pick(410), top = 0, age = 0;
    Labels best = c.val;
    for (int i = 0; i < len; i++) {
      if (c.rank > top) {
        best = c.val;
        top = c.rank;
        age = 0;
      }
      if (++age > 145 && top < goal() - 2)
        break;
      double temp = p.temp * (1.5 - 1.12 * double(i) / len);
      mutate(c, p, temp);
    }
    if (top >= goal() - 2) {
      if (pool.size() < seeds + 3000)
        pool.push_back(best);
      else
        pool[seeds + pick(3000)] = best;
    }
    if (k % 500 == 499)
      fprintf(stderr, "%d starts, best rank %d, %lld moves accepted\n", k + 1,
              record, jumps);
  }
  printf("Seed %llu. %d starts. %lld proposals. %lld shifts scored. %lld moves "
         "accepted. Best rank %d of %d.\n",
         seed, restarts, attempts, trials, jumps, record, goal());
  return 0;
}
