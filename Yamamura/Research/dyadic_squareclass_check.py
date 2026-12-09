"""Independent modular determinant checks of the dyadic square-class formula."""
from math import isqrt, lcm
import sys


def direct_norm(n):
    q = 1 << (n.bit_length() - 1)
    col = [0] * n
    col[0] = q % 8
    for k in range(1, n + 1):
        t = k & -k
        col[k % n] = (col[k % n] + (q // t) * pow(k // t, -1, 8)) % 8
    # Columns of multiplication by qF_n in Z/8[X]/(G_n).
    a = [[(col[(i-j) % n] - col[(n-1-j) % n]) % 8
          for j in range(n-1)] for i in range(n-1)]
    d = 1
    for i in range(n-1):
        r = next(j for j in range(i, n-1) if a[j][i] % 2)
        if r != i:
            a[i], a[r] = a[r], a[i]
            d = -d
        u = a[i][i]
        d = d*u % 8
        iv = pow(u, -1, 8)
        for j in range(i+1, n-1):
            c = a[j][i]*iv % 8
            if c:
                a[j][i:] = [(x-c*y) % 8 for x, y in zip(a[j][i:], a[i][i:])]
    return d % 8


def predicted_norm(n):
    q = 1 << (n.bit_length()-1)
    return (3, 7, 1, 5)[(4*n)//q - 4]


def avoidance_example(primes):
    # Use n=t^2, t=1 mod M and 3q/2 <= n < 7q/4.
    M = lcm(8, *(p for p in primes),
            *(p**j-1 for p in primes for j in range(1,p)))
    e = 3
    while True:
        q = 1 << e
        lo = isqrt(3*q//2-1)+1
        hi = isqrt(7*q//4-1)
        t = lo+(1-lo)%M
        if t <= hi:
            n = t*t
            assert n % M == 1 and predicted_norm(n) == 1
            return M,e,t,n
        e += 1


if __name__ == '__main__':
    limit = int(sys.argv[1]) if len(sys.argv)>1 else 129
    counts = [0]*4
    for n in range(9, limit+1, 2):
        actual = direct_norm(n)
        expected = predicted_norm(n)
        assert actual == expected, (n, actual, expected)
        counts[(actual-1)//2] += 1
    print('Odd degrees checked:', sum(counts), 'norm residues 1,3,5,7:', counts)
    for primes in [(3,), (3,5), (3,5,7), (3,5,7,11)]:
        M,e,t,n = avoidance_example(primes)
        print(f'primes={primes} M={M} e={e} t={t} n={n}')
