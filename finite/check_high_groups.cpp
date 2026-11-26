#include <algorithm>
#include <array>
#include <bitset>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
int main() {
  const int g[] = {0, 1, 2, 4, 5, 6, 8, 9};
  long long configs = 0, phases = 0, overlaps = 0, fails = 0;
  for (int h = 1; h <= 8; h++) {
    int all = (1 << h) - 1, cap = 15;
    for (int cmask = 1 << (h - 1); cmask <= all; cmask++) {
      int d = __builtin_popcount((unsigned)cmask);
      if (d > 7)
        continue;
      int R = 1, Q = 1;
      for (int i = 1; i <= h; i++)
        if (cmask >> (i - 1) & 1)
          R *= i;
      for (int i = 1; i <= h; i++)
        if (R % i == 0)
          Q = lcm(Q, i);
      int t = g[7 - d], budget = 9 - t;
      vector<int> free(R + 1, 1000);
      free[1] = 0;
      for (int r = 2; r <= R; r++)
        if (R % r == 0)
          for (int j = 2; j <= cap; j++)
            if (r % j == 0)
              free[r] = min(free[r], free[r / j] + 1);
      configs++;
      for (int start = 0; start < Q; start++) {
        int residual[256], sizes[256], first = 0;
        residual[0] = R;
        sizes[0] = 0;
        vector<int> solutions[9];
        for (int s = 0; s <= all; s++) {
          if (s) {
            int i = __builtin_ctz((unsigned)s), u = s & (s - 1);
            sizes[s] = sizes[u] + 1;
            residual[s] = residual[u] / gcd(residual[u], gcd(Q, start + i + 1));
          }
          if (sizes[s] + free[residual[s]] <= budget)
            solutions[sizes[s]].push_back(s);
        }
        phases++;
        for (int o = 0; o <= all; o++) {
          if (sizes[o] > t)
            continue;
          overlaps++;
          bool found = false;
          for (int c = max(0, d - sizes[o]);
               c <= min(h - sizes[o], budget) && !found; c++)
            for (auto s : solutions[c])
              if ((s & o) == 0) {
                found = true;
                break;
              }
          if (!found) {
            fails++;
            if (fails <= 30)
              printf("FAIL h=%d Cmask=%d d=%d period=%d start=%d O=%d cap=%d\n",
                     h, cmask, d, Q, start, o, cap);
          }
        }
      }
    }
    printf("h=%d configs=%lld phases=%lld overlaps=%lld fails=%lld\n", h,
           configs, phases, overlaps, fails);
    fflush(stdout);
  }
  return fails ? 1 : 0;
}
