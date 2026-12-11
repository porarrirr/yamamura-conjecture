// Sorted folded rotations: exact check of all short pair relations.
// Input: scale, Fourier degree bound M, number of rotations, then scaled floors.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using U = __uint128_t;

U parse(const std::string& str) {
    U n = 0;
    if (str.empty() || str.size() > 31) std::abort();
    for (char ch : str) {
        if (ch < '0' || ch > '9') std::abort();
        n = n*10 + (ch-'0');
    }
    return n;
}

std::string decimal(U x) {
    std::string s;
    do {
        s.push_back(char('0' + x%10));
        x /= 10;
    } while (x);
    std::reverse(s.begin(),s.end());
    return s;
}

int main() {
    std::string s;
    unsigned M, count;
    if (!(std::cin >> s >> M >> count) || M < 2 || M > 131072 ||
        count < 2 || count > 256) return 1;
    const U scale = parse(s);
    std::vector<U> a;
    a.reserve(std::size_t(count)*(M-1));
    for (unsigned color = 0; color < count; ++color) {
        if (!(std::cin >> s)) return 1;
        const U step = parse(s);
        if (!step || step >= scale) return 1;
        U x = 0;
        for (unsigned h = 1; h < M; ++h) {
            x += step;
            if (x >= scale) x -= scale;
            const U fold = std::min(x,scale-x);
            a.push_back((fold << 8) | color);
        }
    }
    std::sort(a.begin(),a.end());
    U best = scale;
    for (std::size_t j = 1; j < a.size(); ++j) {
        if ((a[j]&255) != (a[j-1]&255))
            best = std::min(best,(a[j]>>8)-(a[j-1]>>8));
    }
    std::cout << decimal(best) << '\n';
    if (best <= U(2)*(M-1)) return 2;
}
