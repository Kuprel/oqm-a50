// Refute assignments of the 23 terminal weights to each candidate core.
// The pivot routine only looks for multipliers. A branch can close only
// by the integer inequalities checked in certify().
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <vector>

using namespace std;
namespace {
using U = uint32_t;
using M = uint64_t;
constexpr int n = 26, edges = 39;
constexpr U vertices = (1u << n) - 1;
int pc(M a) { return __builtin_popcountll(a); }
int first(M a) { return __builtin_ctzll(a); }
M bit(int i) { return M(1) << i; }

struct Row {
  // sign times the sum of the variables in mask is at most rhs.
  M mask = 0;
  int rhs = 0, sign = 1;
};
struct Choice {
  Row small, large;
};

struct Problem {
  U neighbors[n] = {};
  M incident[n] = {};
  vector<Row> rows;
  vector<Choice> splits;

  bool read() {
    int degree[n] = {};
    for (int e = 0; e < edges; ++e) {
      int x, y;
      int read = scanf("%d%d", &x, &y);
      if (!e && read == EOF && feof(stdin))
        return false;
      if (read != 2 || x < 0 || x >= n || y < 0 || y >= n)
        throw runtime_error("invalid graph");
      neighbors[x] |= bit(y);
      neighbors[y] |= bit(x);
      incident[x] |= bit(e);
      incident[y] |= bit(e);
      ++degree[x];
      ++degree[y];
    }
    for (int d : degree)
      if (d != 3)
        throw runtime_error("degree is not three");
    return true;
  }
  // Grow connected subsets of the core. Omitting any of these
  // inequalities would only weaken the test.
  void collect(U s, M touched, U ban, U avail, int count, bool useEight) {
    int cut = 2 * pc(touched) - 3 * count;
    if (cut <= 7 && count <= 11) {
      int cap = cut;
      if (cut >= 6)
        cap += count <= 6 ? 1 : 2;
      rows.push_back({touched, cap});
    } else if (cut == 8 && useEight) {
      if (count <= 8)
        rows.push_back({touched, 11});
      else {
        M inside = touched;
        for (U q = vertices ^ s; q; q &= q - 1)
          inside &= ~incident[first(q)];
        splits.push_back({{touched, 11}, {inside, -12, -1}});
      }
    }
    int limit = useEight ? 12 : 11;
    if (count == limit || cut - 3 * (limit - count) > 8)
      return;
    while (avail) {
      int i = first(avail);
      avail &= avail - 1;
      ban |= bit(i);
      collect(s | bit(i), touched | incident[i], ban,
              avail | (neighbors[i] & ~ban), count + 1, useEight);
    }
  }
  void build(bool useEight) {
    rows.clear();
    splits.clear();
    for (int i = 0; i < edges; ++i)
      rows.push_back({bit(i), 2});
    for (int i = 0; i < n; ++i) {
      U ban = bit(i + 1) - 1;
      collect(bit(i), incident[i], ban, neighbors[i] & ~ban, 1, useEight);
    }
  }
};

long long certificates = 0, cutBranches = 0, integerBranches = 0;
struct Finder {
  // Inverse of a tentative basis of active constraints, the current
  // primal coordinates, and the proposed dual multipliers.
  double inverse[edges][40] = {}, point[edges], dual[edges];
  Row basis[edges];
  explicit Finder(bool perturb) {
    for (int i = 0; i < edges; i++) {
      inverse[i][i] = 1;
      point[i] = 2;
      dual[i] = perturb ? 1 - 1e-7 * ((7123947u * (i + 9278)) % 1021) : 1;
      basis[i] = {bit(i), 2};
    }
  }
  bool certify(Row extra = {}, const double *direction = nullptr) const {
    // Recheck the combination from scratch. With at most 40 rows,
    // |rhs| <= 12 and multipliers <= 2*10^12, all sums fit int64_t.
    constexpr int64_t scale = 1000000;
    int64_t coeff[edges] = {}, rhs = 0;
    auto include = [&](Row row, double value) {
      if (!(value > 0 && value <= 2000000))
        return;
      int64_t multiplier = llround(value * scale);
      assert(multiplier >= 0 && multiplier <= 2000000000000LL);
      rhs += multiplier * row.rhs;
      for (M m = row.mask; m; m &= m - 1)
        coeff[first(m)] += multiplier * row.sign;
    };
    if (direction)
      include(extra, 2000);
    for (int i = 0; i < edges; i++)
      include(basis[i], dual[i] - (direction ? 2000 * direction[i] : 0));
    // Any coefficient shortfall is filled with w_e <= 2.
    // Excess coefficients are harmless because w_e >= 0.
    for (auto c : coeff)
      if (c < scale)
        rhs += 2 * (scale - c);
    if (rhs >= 23 * scale)
      return false;
    ++certificates;
    return true;
  }
  double sum(M mask) const {
    double v = 0;
    for (; mask; mask &= mask - 1)
      v += point[first(mask)];
    return v;
  }
  enum Result { closed, branch, retry };
  Result seek(const vector<Row> &rows, bool perturb) {
    for (int iter = 0; iter < (perturb ? 1000 : 200); ++iter) {
      if (accumulate(point, point + edges, 0.) < 22.999999 && certify())
        return closed;
      Row enter;
      double gap = 1e-7;
      for (int i = 0; i < edges; i++)
        if (-point[i] > gap) {
          gap = -point[i];
          enter = {bit(i), 0, -1};
        }
      for (auto row : rows) {
        double excess = row.sign * sum(row.mask) - row.rhs;
        if (excess > gap) {
          gap = excess;
          enter = row;
        }
      }
      if (!enter.mask)
        return branch;
      double u[40] = {};
      for (M m = enter.mask; m; m &= m - 1) {
        int r = first(m);
        for (int i = 0; i < 40; i++)
          u[i] += inverse[r][i];
      }
      if (enter.sign < 0)
        for (auto &v : u)
          v = -v;
      double ratio = 1e20;
      int j = -1;
      for (int i = 0; i < edges; i++)
        if (u[i] > 1e-7) {
          double q = (dual[i] + (perturb ? 0 : 1e-10)) / u[i];
          if (q < ratio) {
            j = i;
            ratio = q;
          }
        }
      if (j < 0)
        return certify(enter, u) ? closed : retry;
      ratio = dual[j] / u[j];
      basis[j] = enter;
      double step = gap / u[j], scale = 1 / u[j];
      u[j] -= 1;
      for (int i = 0; i < edges; i++)
        dual[i] -= ratio * u[i];
      for (int i = 0; i < edges; i++) {
        point[i] -= inverse[i][j] * step;
        double f = inverse[i][j] * scale;
        for (int h = 0; h < 40; h++)
          inverse[i][h] -= u[h] * f;
      }
    }
    return retry;
  }
};

bool refute(Problem &p, Finder &lp, int depth) {
  auto status = lp.seek(p.rows, true);
  if (status == Finder::closed)
    return true;
  if (status == Finder::retry || depth > 256)
    return false;
  double best = 1e-6;
  Choice pick{};
  for (auto choice : p.splits) {
    double gap =
        min(lp.sum(choice.small.mask) - 11, 12 - lp.sum(choice.large.mask));
    if (gap > best) {
      best = gap;
      pick = choice;
    }
  }
  if (pick.small.mask)
    ++cutBranches;
  else {
    for (int i = 0; i < edges; i++) {
      double x = lp.point[i];
      if (!(x >= 0 && x < 2))
        continue;
      int k = int(x);
      double gap = min(x - k, k + 1 - x);
      if (gap > best) {
        best = gap;
        pick = {{bit(i), k}, {bit(i), -k - 1, -1}};
      }
    }
    if (!pick.small.mask)
      return false;
    ++integerBranches;
  }
  auto copy = make_unique<Finder>(lp);
  p.rows.push_back(pick.small);
  if (!refute(p, *copy, depth + 1))
    return false;
  p.rows.back() = pick.large;
  if (!refute(p, lp, depth + 1))
    return false;
  p.rows.pop_back();
  return true;
}
} // namespace

int main() {
  size_t total = 0, shortProofs = 0;
  while (true) {
    Problem p;
    if (!p.read())
      break;
    ++total;
    p.build(false);
    Finder firstPass(false);
    if (firstPass.seek(p.rows, false) == Finder::closed) {
      ++shortProofs;
      continue;
    }
    p.build(true);
    Finder secondPass(true);
    if (!refute(p, secondPass, 0)) {
      fprintf(stderr, "Unresolved graph on line %zu.\n", total);
      return 1;
    }
  }
  if (certificates !=
      static_cast<long long>(total) + cutBranches + integerBranches)
    return 1;
  printf("%zu graphs rejected, %zu on the first pass. %lld cut splits, %lld "
         "integer splits, %lld integer certificates.\n",
         total, shortProofs, cutBranches, integerBranches, certificates);
}
