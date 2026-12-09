"""Exact local counterexample plus finite support controls (not a proof)."""
from math import isqrt, lcm
from sympy import Matrix, Poly, primerange, resultant, symbols

def main():
    x = symbols("x")
    n = 21
    L = lcm(*range(1, n+1))
    f = Poly(L + sum((L//k)*x**k for k in range(1,n+1)), x)
    q = Poly(sum(x**k for k in range(n)), x)
    P = int(resultant(f,q))
    columns = [(f*Poly(x**j,x)).rem(q) for j in range(n-1)]
    M = Matrix(n-1,n-1,lambda i,j: columns[j].nth(i))
    assert int(M.det()) == P
    assert L == 232792560
    assert P % 2187 == 972 and (n*P) % 2187 == 729
    print("n=21: exact resultant and multiplication determinant agree; local square at 3")
    for n in [1, 2, 3, 9, 21, 100, 1024, 32768, 131072, 131085, 196605]:
        powers = {}
        for p in primerange(2,isqrt(n)+1):
            k = p*p
            while k < n:
                if n < 2*k:
                    assert p not in powers
                    powers[p] = k
                    assert 4*n <= 9*k and p*p <= n
                k *= p
        assert len(powers) <= isqrt(n)
    print("11 finite support controls passed")
if __name__ == "__main__":
    main()
