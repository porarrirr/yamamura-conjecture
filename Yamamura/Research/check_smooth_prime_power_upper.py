from math import isqrt, log, sqrt
from itertools import chain
from bisect import bisect_left, bisect_right

N = 500000
spf = list(range(N + 1))
for p in range(2, isqrt(N) + 1):
    if spf[p] == p:
        for i in range(p*p, N + 1, p):
            if spf[i] == i:
                spf[i] = p
powers = []
for p in range(2, isqrt(N) + 1):
    if spf[p] == p:
        k = p*p
        while k <= N:
            powers.append((k, p))
            k *= p
powers.sort()
ks = [k for k, p in powers]
max_ratio, max_n, count = 0, 0, 0
for n in chain(range(2, 10001), range(10001, N+1, 997), [131072, N]):
    active = powers[bisect_right(ks, n//2):bisect_left(ks, n)]
    # Exact controls for the prime-power injection and sqrt comparison.
    assert len({p for k, p in active}) == len(active) <= isqrt(n)
    assert all(p*p <= n and k < n and n < 2*k and 4*n <= 9*k
               for k, p in active)
    # Numerical sanity control, not a proof. Take chi=-1 at every power.
    worst = sum(4*log(p)/sqrt(k)*max(0, 1/3-abs(log(k)-(log(n)-1/3)))
                for k, p in active)
    assert worst <= log(n) + 1e-12
    if worst/log(n) > max_ratio:
        max_ratio, max_n = worst/log(n), n
    count += 1
print(f"{count} degrees; {len(powers)} prime powers; all exact support/injection checks passed; "
      f"max numerical worst-case ratio {max_ratio:.8f} at n={max_n}")
