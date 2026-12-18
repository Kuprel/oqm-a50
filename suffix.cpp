// Necessary conditions for a Clifford preparation with two free initial
// matchings. Compile with a C++17 compiler. The driver in suffix.py supplies
// the last three matchings as a list of 22 pairs, in circuit order.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

namespace {
constexpr int wires = 23, gates = 22, masks = 1 << wires,
              slots = wires + 2 * gates;
constexpr unsigned impossible = ~0u;
using Labels = vector<int>;
struct Gate {
  int a, b, ia, ib, oa, ob;
};
array<Gate, gates> schedule;
array<int, wires> ends;
int xwords[2048], zwords[4096];
int indexOf[masks], seen[masks], stamp;
vector<Labels> bySupport(2);
Labels choices[wires][wires][wires];

void load() {
  for (int i = 0; i < wires; i++)
    ends[i] = i;
  for (int k = 0; k < gates; k++) {
    int a, b;
    if (!(cin >> a >> b) || a == b || min(a, b) < 0 || max(a, b) >= wires)
      throw runtime_error("Invalid CNOT");
    int u = wires + 2 * k;
    schedule[k] = {a, b, ends[a], ends[b], u, u + 1};
    ends[a] = u;
    ends[b] = u + 1;
  }
  // The twelve shifts of 3189 span C. The degree-eleven bit lets us
  // solve the twelve orthogonality equations from low to high.
  for (int z = 0; z < 4096; z++)
    for (int i = 0; i < 12; i++)
      if (z >> i & 1)
        zwords[z] ^= 3189 << i;
  for (int x = 0; x < 2048; x++) {
    int word = x;
    for (int i = 0; i < 12; i++)
      word |= __builtin_parity(word & (3189 << i)) << (11 + i);
    xwords[x] = word;
  }
}

// For each Pauli the only possible support changes are toggling one end
// when the other is occupied, or keeping the support. Include both CNOT
// orientations and all independent local frames. Gate omission is allowed.
vector<int> supports(int initial) {
  vector<int> reached{initial};
  seen[initial] = ++stamp;
  for (auto g : schedule) {
    int a = 1 << g.a, b = 1 << g.b;
    size_t count = reached.size();
    auto visit = [&](int s) {
      if (seen[s] != stamp) {
        seen[s] = stamp;
        reached.push_back(s);
      }
    };
    for (size_t i = 0; i < count; i++) {
      int s = reached[i];
      if (s & a)
        visit(s ^ b);
      if (s & b)
        visit(s ^ a);
    }
  }
  return reached;
}
struct Small {
  int support, label;
};
vector<Small> shortImages() {
  // Only index target supports that can be reached from one to three wires.
  vector<array<int, 3>> start;
  for (int i = 0; i < wires; i++)
    for (int j = i; j < wires; j++)
      for (int k = j; k < wires; k++) {
        if (i == j && j != k)
          continue;
        start.push_back({i, j, k});
        for (int s : supports((1 << i) | (1 << j) | (1 << k)))
          indexOf[s] = 1;
      }
  for (int x = 0; x < 2048; x++)
    for (int z = 0; z < 4096; z++) {
      int &h = indexOf[xwords[x] | zwords[z]];
      if (!h)
        continue;
      if (h == 1) {
        h = int(bySupport.size());
        bySupport.emplace_back();
      }
      bySupport[h].push_back(x + (z << 11));
    }
  vector<Small> out;
  for (auto key : start) {
    auto [i, j, k] = key;
    int mask = (1 << i) | (1 << j) | (1 << k);
    Labels ids;
    for (int s : supports(mask)) {
      const auto &v = bySupport[indexOf[s]];
      ids.insert(ids.end(), v.begin(), v.end());
    }
    if (i == j && !ids.empty())
      throw runtime_error("Possible weight-one image");
    if (j == k) {
      for (int v : ids)
        out.push_back({mask, v});
      choices[i][j][i] = choices[j][i][i] = ids;
    }
    do {
      choices[key[0]][key[1]][key[2]] = ids;
    } while (next_permutation(key.begin(), key.end()));
  }
  return out;
}

// Two Pauli operators at a wire have five unsigned local Clifford orbits.
// The returned value is a singleton domain (one bit for the orbit).
int orbit(int x, int z) {
  // x and z each contain two bits, one bit per operator.
  return 1 << ((x && z && x != z) ? 4 : (x | z));
}
using Rule = array<int, 4>;
vector<Rule> transitions() {
  vector<Rule> rules;
  for (int x = 0; x < 4; x++)
    for (int z = 0; z < 4; z++)
      for (int y = 0; y < 4; y++)
        for (int w = 0; w < 4; w++) {
          int a = orbit(x, z), b = orbit(y, w);
          rules.push_back({a, b, orbit(x, z ^ w), orbit(x ^ y, w)});
          rules.push_back({a, b, a, b});
        }
  sort(rules.begin(), rules.end());
  rules.erase(unique(rules.begin(), rules.end()), rules.end());
  return rules;
}
const auto rules = transitions();

// Check a necessary condition for two stabilizers. Inputs occupy A and B.
// anti gives the wires of local anticommutation. u,v label target Paulis.
// Each step removes unsupported domain values. Surviving domains can still
// be inconsistent, which only enlarges the candidate family.
unsigned required(int A, int B, int anti, int u, int v) {
  array<int, slots> domain;
  domain.fill(31);
  unsigned forced = 0;
  for (int i = 0; i < wires; i++) {
    int mask = 1 << i;
    int type = anti & mask ? 4 : (!!(A & mask) + 2 * !!(B & mask));
    domain[i] = 1 << type;
    int x = !!(xwords[u & 2047] & mask) + 2 * !!(xwords[v & 2047] & mask);
    int z = !!(zwords[u >> 11] & mask) + 2 * !!(zwords[v >> 11] & mask);
    domain[ends[i]] &= orbit(x, z);
    if (!domain[ends[i]])
      return impossible;
  }
  bool changed = true;
  while (changed) {
    changed = false;
    for (int i = gates - 1; i >= 0; i--) {
      auto g = schedule[i];
      int &a = domain[g.ia], &b = domain[g.ib], &c = domain[g.oa],
          &d = domain[g.ob];
      // A deleted gate has equal orbit on each corresponding input/output.
      if (!(a & c) || !(b & d))
        forced |= 1u << i;
      int A0 = 0, B0 = 0, C0 = 0, D0 = 0;
      for (const auto &r : rules)
        if ((a & r[0]) && (b & r[1]) && (c & r[2]) && (d & r[3])) {
          A0 |= r[0];
          B0 |= r[1];
          C0 |= r[2];
          D0 |= r[3];
        }
      if (!A0)
        return impossible;
      if (A0 != a || B0 != b || C0 != c || D0 != d) {
        a = A0;
        b = B0;
        c = C0;
        d = D0;
        changed = true;
      }
    }
  }
  return forced;
}

// Exclude three independent stabilizers of weight at most two after
// the opening matchings. Supports of size one were already excluded.
// Independent commuting Paulis on the same two wires differ on both,
// and those overlapping on just one wire have equal axes there.
void checkRank(const vector<Small> &forms) {
  int k = int(forms.size());
  vector<vector<bool>> ok(k, vector<bool>(k));
  for (int i = 0; i < k; i++)
    for (int j = 0; j < i; j++) {
      auto [a, x] = forms[i];
      auto [b, y] = forms[j];
      ok[i][j] = x != y && required(a, b, a == b ? a : 0, x, y) != impossible;
      if (!ok[i][j])
        continue;
      for (int h = 0; h < j; h++)
        if (ok[i][h] && ok[j][h] && (x ^ y) != forms[h].label)
          throw runtime_error(
              "Could not exclude three independent short stabilizers");
    }
  cerr << "Found " << k
       << " possible support and target label pairs of weight two.\n";
  cerr << "No weight-one image and no compatible independent triple of "
          "weight-two images.\n";
}

void enumerate() {
  auto forms = shortImages();
  checkRank(forms);
  // A first-layer singleton i must acquire a second endpoint a.
  for (int i = 0; i < wires; i++)
    for (int a = 0; a < wires; a++)
      if (i != a && !choices[i][a][a].empty())
        cout << i << " " << i << " " << a << " " << a << " 0\n";
  // For each Bell pair i,j, choose the second partners a,b. An idle
  // endpoint is its own partner. Repeating this Bell edge or leaving
  // both endpoints idle would force too many short stabilizers.
  for (int i = 0; i < wires; i++)
    for (int j = i + 1; j < wires; j++)
      for (int a = 0; a < wires; a++)
        for (int b = 0; b < wires; b++) {
          if (a == j || b == i || a == b || (a == i && b == j))
            continue;
          int shared = (1 << i) | (1 << j);
          unsigned need = impossible;
          for (int u : choices[i][j][a])
            for (int v : choices[i][j][b])
              if (u != v) {
                need &= required(shared | (1 << a), shared | (1 << b), shared,
                                 u, v);
              }
          if (need != impossible)
            cout << i << " " << j << " " << a << " " << b << " " << need
                 << "\n";
        }
}
} // namespace
int main() {
  try {
    load();
    enumerate();
  } catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
  }
}
