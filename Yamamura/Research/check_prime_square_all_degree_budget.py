from itertools import combinations_with_replacement
from math import comb, isqrt, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))


def oddpart(n):
    while n%2==0:
        n//=2
    return n


def subgroup(q, m, h):
    roots=[a for a in range(1,q) if pow(a,h,q)==1]
    mod=q
    for _ in range(1,m):
        roots=[a+j*mod for a in roots for j in range(q)
               if pow(a+j*mod,h,mod*q)==1]
        mod*=q
    assert len(roots)==h
    return roots


def main():
    cases=0
    for q in (5,7,11,13,19,23,31,43):
        h=oddpart(q-1)
        for m in (2,3,4):
            M=q**m
            roots=subgroup(q,m,h)
            for P in (isqrt(M), M, 2*M+1):
                primes=sorted(p for a in roots for p in range(a,P+1,M)
                              if p%2 and prime(p))
                t=len(primes)
                for k in (1,2,3):
                    bound=h*(1+(P**k-1)//(2*M))
                    assert comb(t+k,k)<=bound
                    if t<=25:
                        products={prod(c) for j in range(k+1)
                                  for c in combinations_with_replacement(primes,j)}
                        assert len(products)==comb(t+k,k)
                        assert all(pow(z,h,M)==1 for z in products)
                    cases+=1
    print('PASS:',cases,'all-order all-degree budgets')


if __name__=='__main__':
    main()
