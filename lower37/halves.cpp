// Enumerate cubic multigraphs on four, six and eight vertices, then
// subdivide their edges. Each line is one possible side of a cut.
// Input parameters: number of cubic vertices, number of subdivision
// vertices, and maximum number on any one edge.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <utility>
#include <vector>

using namespace std;
using Edge = pair<int, int>;
using Graph = vector<Edge>;

namespace {
int n, extra, limit;
int kernels = 0, halves = 0;
int degree[8] = {};
Graph edges;
vector<vector<int>> maps;
vector<int> lengths;

void subdivide(int i, int left) {
  if (i == int(edges.size())) {
    if (left)
      return;
    // Permute the old vertices, then sort lengths on parallel edges.
    // Reject only when an explicit isomorphism gives a smaller list.
    for (const auto &p : maps) {
      vector<int> a;
      for (int j : p)
        a.push_back(lengths[j]);
      for (int j = 0, k; j < i; j = k) {
        k = j + 1;
        while (k < i && edges[k] == edges[j])
          ++k;
        sort(a.begin() + j, a.begin() + k);
      }
      if (a < lengths)
        return;
    }
    int fresh = n;
    for (int j = 0; j < i; j++) {
      auto [u, v] = edges[j];
      for (int t = 0; t < lengths[j]; t++) {
        printf("%d %d ", u, fresh);
        u = fresh++;
      }
      printf("%d %d%c", u, v, j + 1 == i ? '\n' : ' ');
    }
    assert(fresh == n + extra);
    ++halves;
    return;
  }
  int lo = i && edges[i] == edges[i - 1] ? lengths[i - 1] : 0;
  for (int k = lo; k <= min(limit, left); ++k) {
    if (left - k > limit * (int(edges.size()) - i - 1))
      continue;
    lengths[i] = k;
    subdivide(i + 1, left - k);
  }
}

void kernel() {
  vector<int> p(n);
  iota(p.begin(), p.end(), 0);
  maps.clear();
  do {
    Graph image;
    vector<int> order;
    for (auto [u, v] : edges) {
      image.push_back(minmax(p[u], p[v]));
      order.push_back(int(order.size()));
    }
    sort(order.begin(), order.end(),
         [&](int i, int j) { return image[i] < image[j]; });
    int i = 0;
    while (i < int(order.size()) && image[order[i]] == edges[i])
      ++i;
    if (i == int(order.size()))
      maps.push_back(order);
    else if (image[order[i]] < edges[i])
      return;
  } while (next_permutation(p.begin(), p.end()));
  ++kernels;
  lengths.assign(edges.size(), 0);
  subdivide(0, extra);
}

void enumerate(int u, int start) {
  if (u == n) {
    kernel();
    return;
  }
  if (degree[u] == 3) {
    enumerate(u + 1, u + 1);
    return;
  }
  for (int v = start; v < n; v++) {
    if (degree[v] + 1 + (u == v) > 3)
      continue;
    ++degree[u];
    ++degree[v];
    edges.emplace_back(u, v);
    enumerate(u, v);
    edges.pop_back();
    --degree[u];
    --degree[v];
  }
}
} // namespace
int main(int argc, char **argv) {
  if (argc != 4)
    return 1;
  n = atoi(argv[1]);
  extra = atoi(argv[2]);
  limit = atoi(argv[3]);
  if ((n != 4 && n != 6 && n != 8) || extra < 0 || extra > 9 || limit < 1 ||
      limit > 9)
    return 1;
  enumerate(0, 0);
  fprintf(
      stderr,
      "Cubic vertices %d, subdivisions %d, cap %d. %d kernels, %d halves.\n", n,
      extra, limit, kernels, halves);
}
