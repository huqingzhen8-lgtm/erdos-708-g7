// Check all possible pairs involving a target with at most one prime >= 11
// in the intermediate range. No floating point and no interval sampling.
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <iterator>
#include <vector>

using Wide = std::int64_t;
constexpr int threshold = 12348;
constexpr int upper = 504 * 49 - 1;

struct Target {
    int value;
    int min_length;
    int max_length;
    int large_tokens;
    std::vector<int> factors;
};

bool fits(const std::vector<int>& factors, std::size_t at, std::array<int, 3> room) {
    if (at == factors.size()) return true;
    const int p = factors[at];
    for (int bin = 0; bin < 3; ++bin) {
        if (room[bin] < p) continue;
        auto remaining = room;
        remaining[bin] /= p;
        if (fits(factors, at + 1, remaining)) return true;
    }
    return false;
}

int main() {
    std::vector<int> smallest(upper + 1);
    for (int p = 2; p <= upper; ++p) {
        if (smallest[p]) continue;
        for (int j = p; j <= upper; j += p) {
            if (!smallest[j]) smallest[j] = p;
        }
    }
    std::vector<Target> possible;
    for (int a = 2; a <= upper; ++a) {
        Target target{a, std::max(threshold, a), upper, 0, {}};
        for (int n = a; n > 1; n /= smallest[n]) {
            const int p = smallest[n];
            target.factors.push_back(p);
            if (p < 11) continue;
            target.min_length = std::max(target.min_length, 9 * p);
            target.max_length = int(std::min<Wide>(target.max_length, 7LL * p * p - 1));
            ++target.large_tokens;
        }
        if (target.large_tokens <= 2 && target.min_length <= target.max_length)
            possible.push_back(target);
    }
    std::uint64_t checked = 0, automatic = 0;
    std::vector<int> factors;
    for (std::size_t i = 0; i < possible.size(); ++i) {
        const auto& a = possible[i];
        for (std::size_t j = 0; j < i; ++j) {
            const auto& b = possible[j];
            if (a.large_tokens + b.large_tokens > 3) continue;
            const int m = std::max(a.min_length, b.min_length);
            if (m > std::min(a.max_length, b.max_length)) continue;
            if (Wide(a.value) * b.value * 24696 <= Wide(m) * m * m) {
                ++automatic;
                continue;
            }
            factors.clear();
            std::merge(a.factors.rbegin(), a.factors.rend(), b.factors.rbegin(),
                       b.factors.rend(), std::back_inserter(factors), std::greater<int>());
            if (!fits(factors, 0, {m / 9, m / 8, m / 7})) {
                std::cerr << "no certificate: " << m << ' ' << a.value << ' ' << b.value << '\n';
                return 1;
            }
            ++checked;
        }
    }
    std::cout << "distinct pairs screened by inequality: " << automatic
              << "; exact three-bin checks: " << checked << '\n';
}
