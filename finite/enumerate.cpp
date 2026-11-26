#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;
using Int = uint64_t;
struct Solver {
  int M, B, N;
  int A[7]{};
  bool chosen[513]{};
  int fac[513][100]{};
  int powers[100][64]{}, act[513]{};
  vector<int> primes, allowed;
  unordered_set<Int> uniqueTargets;
  long long sets = 0, pfail = 0, phase = 0, fail = 0;
  bool packed[11][11][513]{};
  Solver(int m, int budget) : M(m), B(budget), N(budget - 2) {
    for (int p = 2; p <= M; p++) {
      bool prime = true;
      for (int q = 2; q * q <= p; q++)
        if (p % q == 0)
          prime = false;
      if (prime)
        primes.push_back(p);
    }
    for (int a = 2; a <= M; a++)
      for (int i = 0; i < primes.size(); i++) {
        int x = a, p = primes[i];
        while (x % p == 0) {
          fac[a][i]++;
          x /= p;
        }
      }
    for (int i = 0; i < primes.size(); i++)
      for (int d = 1; d < 64; d++) {
        int k = 0;
        for (; k <= M; k++) {
          int got = 0;
          for (int q = primes[i]; q <= M; q *= primes[i])
            got += min(k, M / q);
          if (got >= d)
            break;
        }
        powers[i][d] = k;
      }
    for (int a = M; a >= 2; a--) {
      bool good = true;
      for (int i = 0; i < primes.size(); i++)
        if (fac[a][i] && primes[i] >= 11 &&
            (primes[i] > M / 3 || (N == 7 && M >= 135 && primes[i] > M / 9)))
          good = false;
      if (good)
        allowed.push_back(a);
    }
    for (int s = B; s >= 0; s--)
      for (int t = 0; t <= B - s; t++)
        for (int x = 1; x <= M; x++) {
          if (x == 1) {
            packed[s][t][x] = true;
            continue;
          }
          if (t == 0)
            continue;
          for (int k = 1; k <= M / (s + 1); k++)
            if (x % k == 0 && packed[s + 1][t - 1][x / k]) {
              packed[s][t][x] = true;
              break;
            }
        }
  }
  bool pairOK[513][513]{};
  void precomputePairs() {
    // Three disjoint slots after covering the other five. Precompute all
    // attainable products with slot capacities floor(M/7), M/8, M/9.
    vector<bool> possible(M * M + 1);
    for (int a = 1; a <= M / 7; a++)
      for (int b = 1; b <= M / 8; b++)
        for (int c = 1; c <= M / 9; c++)
          if (a * b * c <= M * M)
            possible[a * b * c] = true;
    for (int a = 1; a <= M; a++)
      for (int b = 1; b <= M; b++)
        pairOK[a][b] = possible[a * b];
  }
  void analyze() {
    int d[100]{}, cnt[100]{};
    for (int z = 0; z < N; z++)
      for (int j : {A[z]})
        for (int i = 0; i < primes.size(); i++)
          if (fac[j][i]) {
            d[i] += fac[j][i];
            cnt[i]++;
          }
    for (int i = 0; i < primes.size(); i++)
      if (primes[i] >= 11 && cnt[i] && cnt[i] <= 2)
        return;
    sets++;
    Int target = 1;
    for (int k = 0; k < N; k++)
      target *= A[k];
    if (!uniqueTargets.insert(target).second)
      return;
    for (int k = 0; k < N; k++)
      if (gcd(target / A[k], (Int)A[k]) <= (Int)M / B)
        return;
    int single = 0;
    for (int i = 0; i < primes.size(); i++)
      single += powers[i][d[i]];
    if (single <= B)
      return;
    pfail++;
    Int prod[128] = {1};
    int req[128];
    fill(req, req + 128, 11);
    req[0] = 0;
    int base[] = {0, 1, 2, 4, 5, 6, 8};
    for (int mask = 0; mask < (1 << N); mask++) {
      int n = __builtin_popcount((unsigned)mask);
      if (mask) {
        int bit = __builtin_ctz((unsigned)mask);
        prod[mask] = prod[mask ^ (1 << bit)] * A[bit];
      }
      if (n < N)
        req[mask] = min(req[mask], base[n]);
      if (req[mask] > B)
        continue;
      for (int j = 0; j < N; j++)
        if (!(mask >> j & 1)) {
          int z = (int)gcd(prod[mask], (Int)A[j]), to = mask | (1 << j);
          for (int t = 1; req[mask] + t <= min(B, req[to] - 1); t++)
            if (packed[req[mask]][t][z]) {
              req[to] = req[mask] + t;
              break;
            }
        }
    }
    if (req[(1 << N) - 1] <= B)
      return;
    for (int h = 2; h <= M; h++) {
      int bill = 1;
      for (int i = 0; i < primes.size(); i++)
        if (d[i]) {
          const int p = primes[i];
          int t = 0;
          for (; t <= B; t++) {
            int supply = 0;
            for (int q = p; q <= M; q *= p)
              supply += (h % q == 0) ? min(t + 1, M / q) : min(t, M / q);
            if (supply >= d[i])
              break;
          }
          bill += t;
        }
      if (bill <= B)
        return;
    }
    for (int h = 2; h <= M; h++)
      for (int w = 2; w <= M / 2; w++) {
        int bill = 2;
        for (int i = 0; i < primes.size(); i++)
          if (d[i]) {
            const int p = primes[i];
            int t = 0;
            for (; t <= B; t++) {
              int supply = 0;
              for (int q = p; q <= M; q *= p) {
                int c = (h % q == 0) + (w % q == 0);
                supply += max(c, min(t + c, M / q));
              }
              if (supply >= d[i])
                break;
            }
            bill += t;
          }
        if (bill <= B)
          return;
      }
    fail++;
    if (true) {
      printf("hard M%d:", M);
      for (int i = 0; i < N; ++i)
        printf(" %d", A[i]);
      puts("");
    }
  }
  // Each candidate in 'pool' is smaller than all already selected values
  // and is compatible with every selected value under the two-moduli test.
  void extend(const vector<int> &pool, int n) {
    if (n == N) {
      analyze();
      return;
    }
    int needed = N - n;
    if ((int)pool.size() < needed)
      return;
    vector<int> deficient;
    for (int i = 0; i < n; i++)
      for (int j : support[A[i]]) {
        if (find(deficient.begin(), deficient.end(), j) == deficient.end()) {
          int used = 0;
          for (int k = 0; k < n; k++)
            used += fac[A[k]][j] != 0;
          if (used < 3) {
            if (used + needed < 3)
              return;
            int supplies = 0;
            for (int a : pool)
              if (fac[a][j])
                ++supplies;
            if (used + supplies < 3)
              return;
            deficient.push_back(j);
          }
        }
      }
    for (int i = 0; i + needed <= (int)pool.size(); ++i) {
      int a = pool[i];
      bool closed = true;
      for (int b = 2 * a; b <= M; b += a)
        if (!chosen[b]) {
          closed = false;
          break;
        }
      if (!closed)
        continue;
      bool ok = true;
      for (int j : support[a]) {
        int present = 1;
        for (int k = 0; k < n; k++)
          present += fac[A[k]][j] != 0;
        if (present + needed - 1 < 3) {
          ok = false;
          break;
        }
      }
      if (!ok)
        continue;
      A[n] = a;
      chosen[a] = true;
      if (needed == 1)
        analyze();
      else {
        vector<int> next;
        for (int j = i + 1; j < (int)pool.size(); ++j)
          if (N != 7 || !pairOK[a][pool[j]])
            next.push_back(pool[j]);
        extend(next, n + 1);
      }
      chosen[a] = false;
    }
  }
  vector<int> support[513];
  void start() {
    vector<int> pool;
    if (allowed.empty() || allowed[0] != M)
      return;
    for (int a : allowed) {
      if (a <= M / B)
        break;
      if (N == 6 && packed[6][2][a]) {
        if (a == M)
          return;
        continue;
      }
      for (int j = 0; j < (int)primes.size(); j++)
        if (primes[j] >= 11 && fac[a][j])
          support[a].push_back(j);
      if (a != M && (N != 7 || !pairOK[M][a]))
        pool.push_back(a);
    }
    A[0] = M;
    chosen[M] = true;
    extend(pool, 1);
  }
  void run() {
    precomputePairs();
    start();
    printf("M %d sets %lld prime_fail %lld fail %lld\n", M, sets, pfail, fail);
    fflush(stdout);
  }
};
int main(int argc, char **argv) {
  int start = argc > 1 ? atoi(argv[1]) : 8, end = argc > 2 ? atoi(argv[2]) : 99,
      b = argc > 3 ? atoi(argv[3]) : 10;
  if (start < 8 || end > 512 || start > end || (b != 8 && b != 9))
    return 2;
  for (int m = start; m <= end; m++) {
    auto s = new Solver(m, b);
    s->run();
    delete s;
  }
}
