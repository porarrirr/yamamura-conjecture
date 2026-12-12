"""Reject every eligible unlifted 11-phase prime in (10^9, 10^10]."""
from sys import stdin
from itertools import islice
from flint import fmpz
from check_frobenius_row_cross_cut import chart_modulus


def product(a):
    while len(a)>1:
        a=[a[i]*a[i+1] if i+1<len(a) else a[i] for i in range(0,len(a),2)]
    return a[0]


if __name__=="__main__":
    # Feed the C++ segmented sieve in #776, hi=10^10, lo=10^9+1.
    Q=chart_modulus()
    count=0
    last=10**9
    total=0
    while True:
        P=[int(s) for s in islice(stdin,25000)]
        if not P:
            break
        assert P[0]>last and P[-1]<=10**10
        assert all(a<b for a,b in zip(P,P[1:])) and all(p%66==1 for p in P)
        last=P[-1];total+=len(P)
        G=[fmpz(p) for p in P if p%121!=1]
        if G:
            assert Q.gcd(product(G))==1
            count+=len(G)
    assert count==18373120
    print("nonlifted split candidates",count,"all split inputs",total,"through 10^10",flush=True)
