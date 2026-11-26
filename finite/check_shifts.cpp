#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using U = uint64_t;
int cover(U need, int left, std::vector<std::pair<U, int>> v, int smallest) {
  if (need == 1)
    return smallest;
  if (!left)
    return -1;
  for (auto &s : v)
    s.first = std::gcd(need, s.first);
  std::sort(v.rbegin(), v.rend());
  if (v.empty() || v[0].first == 1)
    return -1;
  U bound = need;
  for (int i = 0; i < left && i < (int)v.size(); i++)
    bound = (bound - 1) / v[i].first + 1;
  if (bound > 1)
    return -1;
  U prev = 0;
  for (int k = 0; k < (int)v.size() && v[k].first > 1; k++)
    if (prev != v[k].first) {
      prev = v[k].first;
      int j = cover(need / prev, left - 1, {v.begin() + k + 1, v.end()},
                    std::min(smallest, v[k].second));
      if (j >= 0)
        return j;
    }
  return -1;
}
int main() {
  std::string line;
  while (getline(std::cin, line)) {
    std::istringstream ss(line);
    int m, a, n = 0;
    ss >> m;
    U demand = 1, L = 1;
    while (ss >> a)
      demand *= a, ++n;
    std::vector<int> qs;
    for (int p = 2; p <= m; p++) {
      bool prime = true;
      for (int q = 2; q * q <= p; q++)
        if (p % q == 0)
          prime = false;
      if (!prime || demand % p)
        continue;
      U power = p;
      while (power * p <= m && demand % (power * p) == 0)
        power *= p;
      L *= power;
      for (int q = p; q <= (int)power; q *= p)
        qs.push_back(q);
    }
    if (m > 512 || n > 7 || L > 12000000) {
      std::cerr << "CRT period exceeds the verifier memory bound" << std::endl;
      return 2;
    }
    std::vector<U> table(L + m + 1, 1);
    for (int q : qs) {
      int p = 2;
      while (q % p)
        p++;
      for (U k = 0; k < table.size(); k += q)
        table[k] *= p;
    }
    long check = 0;
    for (U x = 0; x < L;) {
      ++check;
      int used = -1;
      std::vector<std::pair<U, int>> vals;
      for (int j = m - 1; j >= 0; j--) {
        U val = table[x + j];
        if (val > 1)
          vals.emplace_back(val, j);
      }
      // Look for rapid positive witness toward the right side.
      for (int margin : {m / 4, m / 10, 0}) {
        U left = demand;
        U blocked[10];
        int k = 0, mi = m;
        while (k < n + 2 && left > 1) {
          U best = 1;
          int id = -1;
          for (int i = 0; i < (int)vals.size() && vals[i].second >= margin;
               i++) {
            bool taken = false;
            for (int t = 0; t < k; t++)
              taken |= (blocked[t] == i);
            if (taken)
              continue;
            U value = std::gcd(vals[i].first, left);
            if (value > best) {
              best = value;
              id = i;
            }
          }
          if (id < 0)
            break;
          left /= best;
          blocked[k++] = id;
          mi = std::min(mi, vals[id].second);
        }
        if (left == 1) {
          used = mi;
          break;
        }
      }
      if (used < 0)
        used = cover(demand, n + 2, vals, m);
      if (used < 0) {
        std::cout << "FAIL " << m << " " << demand << " " << x << " " << L
                  << std::endl;
        return 1;
      }
      x += used + 1;
    }
    std::cout << m << " " << demand << " " << L << " " << check << " OK"
              << std::endl;
  }
}
