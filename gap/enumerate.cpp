#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using WideProduct = unsigned __int128;
constexpr int MAX = 12347;
struct Item {
  vector<int> factors, large_primes;
};
Item item[MAX + 1];
int maximum, selected[7], incidences[MAX + 1]{};
uint64_t leaf_count = 0, branch_count = 0, one_modulus = 0;
FILE *hard_output;
unordered_map<int, bool> packed;
vector<int> active;
// Place prime factors in three labeled bins. Equal remaining capacities are
// interchangeable.
bool pack_three(const vector<int> &factors, int i, int a, int b, int c) {
  if (i == (int)factors.size())
    return true;
  int p = factors[i];
  if (p <= a && pack_three(factors, i + 1, a / p, b, c))
    return true;
  if (b != a && p <= b && pack_three(factors, i + 1, a, b / p, c))
    return true;
  return c != a && c != b && p <= c && pack_three(factors, i + 1, a, b, c / p);
}
bool pair_fits(int a, int b) {
  int z = a * b;
  auto it = packed.find(z);
  if (it != packed.end())
    return it->second;
  vector<int> factors;
  auto &u = item[a].factors, &v = item[b].factors;
  merge(u.begin(), u.end(), v.begin(), v.end(), back_inserter(factors),
        greater<int>());
  return packed[z] =
             pack_three(factors, 0, maximum / 7, maximum / 8, maximum / 9);
}
bool allowed(int a) {
  for (int p : item[a].large_primes)
    if (9 * p > maximum || 7 * p * p <= maximum)
      return false;
  return true;
}
struct Hasher {
  size_t operator()(WideProduct k) const {
    return (uint64_t)k ^ (uint64_t)(k >> 64) * 0x9e3779b9;
  }
};
unordered_set<WideProduct, Hasher> tested_products;
static unsigned long long two_moduli = 0, valuation_count = 0,
                          pairing_count = 0, unresolved = 0;
bool pack_four(vector<int> const &factors, int i, array<int, 4> caps) {
  if (i == (int)factors.size())
    return true;
  int p = factors[i];
  for (int j = 0; j < 4; j++)
    if (caps[j] >= p) {
      auto tmp = caps;
      tmp[j] /= p;
      if (pack_four(factors, i + 1, tmp))
        return true;
    }
  return false;
}
// The five-pair lemma repaid ten large-prime tokens. The four largest of the
// original tokens dominate the four residual tokens after sorting.
bool five_pairs_and_tail() {
  vector<int> large_primes, small;
  for (int a : selected) {
    int cnt = 0;
    for (int p : item[a].factors) {
      if (p >= 11) {
        large_primes.push_back(p);
        cnt++;
      } else
        small.push_back(p);
    }
    if (cnt != 2)
      return false;
  }
  sort(large_primes.rbegin(), large_primes.rend());
  sort(small.rbegin(), small.rend());
  large_primes.resize(4);
  sort(large_primes.begin(), large_primes.end());
  do {
    array<int, 4> c;
    for (int i = 0; i < 4; i++)
      c[i] = maximum / ((6 + i) * large_primes[i]);
    if (pack_four(small, 0, c))
      return true;
  } while (next_permutation(large_primes.begin(), large_primes.end()));
  return false;
}
bool individual_valuations() {
  vector<int> factors;
  for (int a : selected)
    factors.insert(factors.end(), item[a].factors.begin(),
                   item[a].factors.end());
  sort(factors.begin(), factors.end());
  int cost = 0;
  for (int i = 0; i < (int)factors.size();) {
    int j = i + 1;
    while (j < (int)factors.size() && factors[j] == factors[i])
      j++;
    int p = factors[i], needed = j - i;
    int t = 0;
    for (; cost + t <= 9; t++) {
      int y = 0;
      for (int q = p; q <= maximum; q *= p)
        y += min(t, maximum / q);
      if (y >= needed)
        break;
    }
    cost += t;
    if (cost > 9)
      return false;
    i = j;
  }
  return true;
}
bool two_factors(int x, int s) {
  for (int d = 1; d * d <= x; d++)
    if (x % d == 0 && d <= maximum / (s + 2) && x / d <= maximum / (s + 1))
      return true;
  return false;
}
bool two_moduli_test(WideProduct T) {
  for (int i = 0; i < 7; i++)
    for (int j = 0; j < 7; j++)
      if (i != j) {
        int a = selected[i], b = selected[j];
        WideProduct part = T / (a * b);
        int g1 = gcd(int(part % a), a);
        int g2 = gcd(int(T / b % b), b);
        if ((g1 <= maximum / 7 && two_factors(g2, 7)) ||
            (g2 <= maximum / 9 && two_factors(g1, 6)))
          return true;
      }
  return false;
}

void check() {
  ++leaf_count;
  assert(active.size() <= 4);
  for (int p : active)
    assert(incidences[p] >= 3);
  WideProduct T = 1;
  for (int a : selected)
    T *= a;
  if (!tested_products.insert(T).second)
    return;
  for (int a : selected)
    if (gcd((int)(T / a % a), a) <= maximum / 9) {
      ++one_modulus;
      return;
    }

  if (individual_valuations()) {
    valuation_count++;
    return;
  }
  if (two_moduli_test(T)) {
    two_moduli++;
    return;
  }
  if (five_pairs_and_tail()) {
    pairing_count++;
    return;
  }
  unresolved++;
  {
    fprintf(hard_output, "hard %d", maximum);
    for (int a : selected)
      fprintf(hard_output, " %d", a);
    fprintf(hard_output, "\n");
  }
}
void add_primes(int a) {
  for (int p : item[a].large_primes)
    if (incidences[p]++ == 0)
      active.push_back(p);
}
void remove_primes(int a) {
  for (auto i = item[a].large_primes.rbegin(); i != item[a].large_primes.rend();
       ++i)
    if (--incidences[*i] == 0) {
      assert(!active.empty() && active.back() == *i);
      active.pop_back();
    }
}
void extend_clique(int n, const vector<int> &candidates) {
  int slots_left = 7 - n;
  if ((int)candidates.size() < slots_left)
    return;
  ++branch_count;
  vector<int> needed;
  int missing = 0;
  for (int p : active)
    if (incidences[p] < 3) {
      int miss = 3 - incidences[p];
      if (miss > slots_left)
        return;
      needed.push_back(p);
      missing += miss;
    }
  if (missing > 2 * slots_left)
    return;
  vector<int> pool;
  int supply[4]{};
  for (int a : candidates) {
    // selected new large prime creates two outstanding incidence obligations.
    // One original can satisfy at most two such obligations.
    int introduced = 0, repaid = 0;
    for (int p : item[a].large_primes) {
      introduced += incidences[p] == 0;
      repaid += incidences[p] == 1 || incidences[p] == 2;
    }
    if (introduced && (slots_left < 3 || active.size() + introduced > 4))
      continue;
    if (missing - repaid + 2 * introduced > 2 * (slots_left - 1))
      continue;
    bool ok = true;
    for (int j = 0; j < (int)needed.size(); j++)
      if (a % needed[j] == 0)
        supply[j]++;
      else if (incidences[needed[j]] + slots_left == 3)
        ok = false;
    if (ok)
      pool.push_back(a);
  }
  if ((int)pool.size() < slots_left)
    return;
  for (int j = 0; j < (int)needed.size(); j++)
    if (supply[j] + incidences[needed[j]] < 3)
      return;
  // Intersect the remaining suffix with the new vertex's incompatibility
  // neighborhood.
  for (int i = 0; i + slots_left <= (int)pool.size(); i++) {
    int a = pool[i];
    selected[n] = a;
    add_primes(a);
    if (slots_left == 1)
      check();
    else {
      vector<int> next;
      for (int j = i + 1; j < (int)pool.size(); j++)
        if (!pair_fits(a, pool[j]))
          next.push_back(pool[j]);
      extend_clique(n + 1, next);
    }
    remove_primes(a);
  }
}
int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  int low = std::stoi(argv[1]), high = std::stoi(argv[2]);
  if (low < 513 || high > MAX || high < low)
    return 2;
  hard_output = fopen(argv[3], "w");
  if (!hard_output)
    return 3;
  static_assert(std::numeric_limits<int>::max() >= 2147483647);
  static_assert(sizeof(WideProduct) * 8 >= 128);
  for (int a = 2; a <= high; a++) {
    int x = a;
    for (int p = 2; p * p <= x; p++)
      while (x % p == 0) {
        item[a].factors.push_back(p);
        x /= p;
      }
    if (x > 1)
      item[a].factors.push_back(x);
    reverse(item[a].factors.begin(), item[a].factors.end());
    for (int p : item[a].factors)
      if (p >= 11 &&
          (item[a].large_primes.empty() || item[a].large_primes.back() != p))
        item[a].large_primes.push_back(p);
  }
  for (maximum = low; maximum <= high; maximum++) {
    const bool eligible = allowed(maximum);
    vector<int> pool;
    if (eligible) {
      for (int a = maximum - 1; a > maximum / 7; a--)
        if (allowed(a) && !pair_fits(maximum, a))
          pool.push_back(a);
      selected[0] = maximum;
      add_primes(maximum);
      extend_clique(1, pool);
      remove_primes(maximum);
    }
    assert(active.empty());
    assert(tested_products.size() == one_modulus + valuation_count +
                                         two_moduli + pairing_count +
                                         unresolved);
    cout << maximum << "," << eligible << "," << pool.size() << ","
         << branch_count << "," << leaf_count << "," << tested_products.size()
         << "," << one_modulus << "," << valuation_count << "," << two_moduli
         << "," << pairing_count << "," << unresolved << "\n";
    valuation_count = two_moduli = pairing_count = unresolved = 0;
    packed.clear();
    tested_products.clear();
    leaf_count = branch_count = one_modulus = 0;
  }
  if (fclose(hard_output) != 0)
    return 4;
  return std::cout.flush() ? 0 : 5;
}
