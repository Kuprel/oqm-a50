// Join the two halves by matching their degree-two vertices.
// The only reasons for skipping a matching are a small dense subgraph,
// disconnection, or an explicitly equal relabelled adjacency list.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;
namespace {
using Edge = pair<int, int>;
using Graph = vector<Edge>;
using U = uint32_t;
int pc(U a) { return __builtin_popcount(a); }
int first(U a) { return __builtin_ctz(a); }
U bit(int i) { return 1u << i; }
int sizeA, boundary;
int minSize[4];

struct Half {
  int cubic;
  Graph edges;
  vector<int> code;
  vector<int> order;
};

// For a set M of h specified matching edges, profile[i] is the smallest
// size of a vertex set containing their local endpoints with at least
// i-h more internal edges than vertices. Entries above index 12 are
// unused. It suffices to keep the entries with nonnegative index.
using Profile = array<uint8_t, 13>;
map<Profile, int> ids[10];
vector<uint8_t> compatible[10];
bool profiles(Half &side) {
  int n = side.cubic + boundary;
  U incident[15] = {};
  for (int i = 0; i < int(side.edges.size()); i++) {
    auto [u, v] = side.edges[i];
    incident[u] |= bit(i);
    incident[v] |= bit(i);
  }
  Profile empty;
  empty.fill(64);
  vector<Profile> table(bit(boundary), empty);
  U outside[1 << 15];
  outside[0] = 0;
  // Combine edge incidence masks on the complement, so that an inside
  // edge is counted once regardless of loops and repeated endpoints.
  for (U v = 1; v < bit(n); ++v)
    outside[v] = outside[v & (v - 1)] | incident[first(v)];
  for (U v = 0; v < bit(n); ++v) {
    int size = pc(v);
    int excess = int(side.edges.size()) - pc(outside[(bit(n) - 1) ^ v]) - size;
    for (int e = 0; e <= 3; e++)
      if (v && excess >= e && size < minSize[e])
        return false;
    U m = v >> side.cubic;
    int i = pc(m) + excess;
    if (i >= 0) {
      // Larger values can never be queried, but they still give
      // upper bounds on sizes at every smaller index.
      i = min(i, 12);
      table[m][i] = min<int>(table[m][i], size);
    }
  }
  // Dropping one required endpoint reduces the index by one.
  for (int m = int(bit(boundary)) - 1; m >= 0; m--) {
    auto &p = table[m];
    for (int j = 11; j >= 0; --j)
      p[j] = min(p[j], p[j + 1]);
    for (U q = m; q; q &= q - 1) {
      auto &a = table[m ^ bit(first(q))];
      for (int j = 0; j < 12; ++j)
        a[j] = min(a[j], p[j + 1]);
    }
  }
  for (U m = 0; m < bit(boundary); ++m) {
    auto &dict = ids[pc(m)];
    auto entry = dict.emplace(table[m], int(dict.size()));
    side.code.push_back(entry.first->second);
  }
  // Try the most constrained endpoints first. Only the order depends
  // on this heuristic. All unused matching partners will be tried.
  U selected = 0;
  while (pc(selected) < boundary) {
    int best = 1000000, chosen = -1;
    for (int j = 0; j < boundary; j++)
      if (!(selected & bit(j))) {
        int value = 0;
        for (U r = selected;; r = (r - 1) & selected) {
          auto &p = table[r | bit(j)];
          for (int k = 1; k <= 4; ++k)
            value += min<int>(14, p[k]);
          if (!r)
            break;
        }
        if (value < best) {
          best = value;
          chosen = j;
        }
      }
    assert(chosen >= 0);
    selected |= bit(chosen);
    side.order.push_back(chosen);
  }
  return true;
}

vector<Half> read(int cubic) {
  string name = "c" + to_string(cubic) + "_" + to_string(boundary) + ".txt";
  ifstream file(name);
  assert(file);
  vector<Half> out;
  int u, v;
  while (file >> u) {
    Half h;
    h.cubic = cubic;
    int n = cubic + boundary, degree[15] = {};
    for (int i = 0; i < 3 * cubic / 2 + boundary; i++) {
      if (i)
        file >> u;
      file >> v;
      assert(file && u >= 0 && v >= 0 && u < n && v < n);
      ++degree[u];
      ++degree[v];
      h.edges.emplace_back(u, v);
    }
    for (int i = 0; i < n; i++)
      assert(degree[i] == (i < cubic ? 3 : 2));
    if (profiles(h))
      out.push_back(std::move(h));
  }
  assert(file.eof() && !out.empty());
  return out;
}

bool allowed(const Profile &a, const Profile &b, int h) {
  // Taking the union adds at least h edges. If the two indices
  // sum to e+h, the union has excess at least e.
  for (int e = 0; e <= 3; e++)
    for (int i = 0; i <= e + h; ++i)
      if (a[i] + b[e + h - i] < minSize[e])
        return false;
  return true;
}
void compile() {
  for (int h = 1; h <= boundary; ++h) {
    auto &c = ids[h];
    auto &matrix = compatible[h];
    matrix.resize(c.size() * c.size());
    for (const auto &[p, i] : c)
      for (const auto &[q, j] : c)
        matrix[i * c.size() + j] = allowed(p, q, h);
  }
}

struct Cubic {
  int adj[26][3] = {}, degree[26] = {};
  U hood[26] = {};
  void add(int i, int j) {
    assert(degree[i] + 1 + (i == j) <= 3 && degree[j] < 3);
    adj[i][degree[i]++] = j;
    adj[j][degree[j]++] = i;
    hood[i] |= bit(j);
    hood[j] |= bit(i);
  }
  U grow(U mask) const {
    U out = 0;
    for (; mask; mask &= mask - 1)
      out |= hood[first(mask)];
    return out;
  }
  bool connected() const {
    U set = 1;
    while (true) {
      U next = set | grow(set);
      if (next == set)
        return pc(set) == 26;
      set = next;
    }
  }
  // Choose a numbering by distance counts and color refinement.
  // This need not be canonical. Duplicate suppression compares ALL
  // 78 incidences after renumbering, never just the colors or a hash.
  string key() const {
    U label[26], col[26];
    int order[26];
    for (int i = 0; i < 26; i++) {
      assert(degree[i] == 3);
      U v = bit(i), seen = v, t = 0;
      for (int j = 0; j < 6; ++j) {
        v = grow(v) & ~seen;
        seen |= v;
        t = 32 * t + pc(v);
      }
      label[i] = t;
      order[i] = i;
    }
    int classes = 0, breaks = 0;
    for (int step = 0; step < 36; step++) {
      if (step)
        for (int i = 0; i < 26; i++) {
          U c[3];
          for (int j = 0; j < 3; j++)
            c[j] = col[adj[i][j]];
          sort(c, c + 3);
          label[i] = col[i] * 32768 + c[0] * 1024 + c[1] * 32 + c[2];
        }
      sort(order, order + 26,
           [&](int i, int j) { return label[i] < label[j]; });
      int m = 0, split = -1;
      for (int i = 0; i < 26; i++) {
        if (i && label[order[i - 1]] != label[order[i]])
          ++m;
        else if (i && split < 0)
          split = order[i - 1];
        col[order[i]] = m;
      }
      if (m == 25)
        break;
      if (step && classes == m) {
        assert(split >= 0);
        col[split] = 26;
        if (++breaks > 3)
          break;
      }
      classes = m;
    }
    int pos[26];
    for (int i = 0; i < 26; i++)
      pos[order[i]] = i;
    string result;
    for (int i : order) {
      int c[3];
      for (int j = 0; j < 3; ++j)
        c[j] = pos[adj[i][j]];
      sort(c, c + 3);
      for (int x : c)
        result += char(x);
    }
    return result;
  }
};

unordered_set<string> seen;
long long matches = 0, disconnected = 0;
int partner[9];
U leftMask[512] = {}, rightMask[512] = {};
void emit(const Half &a, const Half &b) {
  ++matches;
  Cubic g;
  for (auto [x, y] : a.edges)
    g.add(x, y);
  for (auto [x, y] : b.edges)
    g.add(sizeA + x, sizeA + y);
  for (int i = 0; i < boundary; i++)
    g.add(a.cubic + i, sizeA + b.cubic + partner[i]);
  if (!g.connected()) {
    ++disconnected;
    return;
  }
  if (!seen.insert(g.key()).second)
    return;
  for (auto [x, y] : a.edges)
    printf("%d %d ", x, y);
  for (auto [x, y] : b.edges)
    printf("%d %d ", sizeA + x, sizeA + y);
  for (int i = 0; i < boundary; i++)
    printf("%d %d%c", a.cubic + i, sizeA + b.cubic + partner[i],
           i + 1 == boundary ? '\n' : ' ');
}

void join(const Half &a, const Half &b, int n, U available) {
  if (n == boundary) {
    emit(a, b);
    return;
  }
  int x = a.order[n];
  for (U t = available; t; t &= t - 1) {
    int y = first(t);
    U i = 0;
    // All subsets of the matched pairs containing the new pair.
    for (; i < bit(n); ++i) {
      U l = leftMask[i] | bit(x), r = rightMask[i] | bit(y);
      int h = pc(i) + 1;
      if (!compatible[h][a.code[l] * ids[h].size() + b.code[r]])
        break;
      leftMask[i + bit(n)] = l;
      rightMask[i + bit(n)] = r;
    }
    if (i == bit(n)) {
      partner[x] = y;
      join(a, b, n + 1, available ^ bit(y));
    }
  }
}
} // namespace

int main(int argc, char **argv) {
  if (argc != 2)
    return 1;
  sizeA = atoi(argv[1]);
  if (sizeA < 11 || sizeA > 13)
    return 1;
  boundary = sizeA - 4;
  minSize[0] = sizeA == 13 ? 6 : 1;
  minSize[1] = sizeA == 13 ? 10 : sizeA == 12 ? 8 : 3;
  minSize[2] = sizeA;
  minSize[3] = 14;
  auto a = read(4), b = read(26 - sizeA - boundary);
  compile();
  for (size_t i = 0; i < a.size(); ++i)
    for (size_t j = (sizeA == 13 ? i : 0); j < b.size(); ++j)
      join(a[i], b[j], 0, bit(boundary) - 1);
  fprintf(stderr,
          "s=%d. Sides %zu x %zu. %lld matchings, %lld disconnected, %zu "
          "graphs to check.\n",
          sizeA, a.size(), b.size(), matches, disconnected, seen.size());
}
