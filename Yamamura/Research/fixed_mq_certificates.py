"""Exact certificates for all n=11q or 15q (q prime). Python stdlib only."""
from math import gcd, isqrt, lcm, prod
from functools import cache

FACTORS = {
    11: [683, 152204631679, 442897882861745106867905569451],
    15: [19, 31, 61, 61, 241, 81701, 58507483, 5384925781,
         2720190787416872436200766005701, 2545023458820071],
}
HARMONIC = {11: [97, 863], 15: [29, 41233]}
CERTS = {
    152204631679: [2, 3, 3, 11, 11, 37, 1888723],
    1888723: [2, 3, 3, 11, 9539],
    442897882861745106867905569451: [2, 5, 5, 11, 13, 491, 168427577, 749036307444289],
    168427577: [2, 2, 2, 2423, 8689],
    749036307444289: [2, 2, 2, 2, 2, 2, 3, 38239, 102022301],
    102022301: [2, 2, 5, 5, 1020223],
    1020223: [2, 3, 3, 3, 7, 2699],
    2720190787416872436200766005701: [2, 2, 3, 3, 5, 5, 439, 541425401519, 2129507, 5971379],
    541425401519: [2, 41, 47, 349, 383, 1051],
    2129507: [2, 1064753],
    1064753: [2, 2, 2, 2, 13, 5119],
    5971379: [2, 7, 426527],
    2545023458820071: [2, 5, 6163, 41295204589],
    41295204589: [2, 2, 3, 11, 29, 569, 18959],
    5384925781: [2, 2, 3, 5, 13, 17, 227, 1789],
    58507483: [2, 3, 11, 67, 101, 131],
}
WITNESSES = {11: {3: 5, 7: 43, 683: 19, 863: 17, 152204631679: 3,
                  442897882861745106867905569451: 41},
             15: {3: 23, 7: 61, 11: 83, 19: 149, 31: 7,
                  58507483: 149, 2545023458820071: 43}}

@cache
def prime(n):
    if n < 10**6:
        return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))
    fac = CERTS[n]
    if prod(fac) != n-1 or not all(prime(r) for r in fac):
        return False
    # Lucas primality criterion (different witnesses allowed for each r).
    return all(any(pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//r,n)-1,n)==1
                   for a in range(2,1000)) for r in set(fac))

def matrix(n, terms):
    # Multiplication by sum c*x^k on Z[x]/(1+...+x^(n-1)).
    A = [[0]*(n-1) for _ in range(n-1)]
    for j in range(n-1):
        for k,c in terms:
            i=(j+k)%n
            if i==n-1:
                for row in A: row[j]-=c
            else: A[i][j]+=c
    return A

def bareiss(A):
    A=[row[:] for row in A]; d=1; sign=1; n=len(A)
    for k in range(n-1):
        if not A[k][k]:
            i=next((i for i in range(k+1,n) if A[i][k]),None)
            if i is None: return 0
            A[k],A[i]=A[i],A[k];sign=-sign
        t=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                z=A[i][j]*t-A[i][k]*A[k][j]
                assert z%d==0
                A[i][j]=z//d
            A[i][k]=0
        d=t
    return sign*A[-1][-1]

def detmod(A,p):
    A=[[x%p for x in row] for row in A]; d=1; n=len(A)
    for k in range(n):
        i=next((i for i in range(k,n) if A[i][k]),None)
        if i is None:return 0
        if i!=k: A[k],A[i]=A[i],A[k];d=-d
        t=A[k][k]; d=d*t%p; inv=pow(t,-1,p)
        for i in range(k+1,n):
            c=A[i][k]*inv%p
            if c:
                for j in range(k+1,n):A[i][j]=(A[i][j]-c*A[k][j])%p
            A[i][k]=0
    return d%p

def first_band(n,p):
    assert prime(p) and n%4==1
    Q=p
    while Q*p<=n:Q*=p
    assert Q<=n<2*Q
    assert pow(n%p,(p-1)//2,p)==p-1
    return Q,n%p

def main():
    for m in FACTORS:
        L=lcm(*range(1,m+1)); terms=[(j,L//j) for j in range(1,m+1)]
        X=bareiss(matrix(m,terms));Y=sum(c for _,c in terms)
        assert X==prod(FACTORS[m]) and Y==prod(HARMONIC[m])
        assert all(prime(q) for q in FACTORS[m]+HARMONIC[m])
        exceptions={q for q in FACTORS[m]+HARMONIC[m] if q>m and m*q%4==1}
        small={q for q in range(2,m+1) if prime(q) and m*q%4==1}
        assert exceptions|small==set(WITNESSES[m])|({11} if m==11 else set())
        print('m',m,'X',X,'Y',Y,'exceptional primes',sorted(exceptions))
        for q,p in WITNESSES[m].items():
            print('certificate',m*q,p,*first_band(m*q,p))
    n,p,Q=121,13,13
    terms=[(j*Q,pow(j,-1,p)) for j in range(1,n//Q+1)]
    R=detmod(matrix(n,terms),p)
    assert R==7 and n*R%p==2 and pow(n*R%p,(p-1)//2,p)==p-1
    print('certificate',n,p,Q,R,n*R%p)
    print('all exact certificates passed; Lucas nodes',len(CERTS))

if __name__=='__main__':main()
