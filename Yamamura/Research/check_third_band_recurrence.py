"""Exact independent checks for third-band recurrence and shifted-square transfer."""
from math import gcd
from sympy import Poly, Symbol, primerange

x = Symbol('x')

def recurrence(n, modulus=None):
    # u_n = trace of [[-3,-12],[1,0]]^n; binary matrix powering.
    def mul(A,B):
        C = tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2)) for i in range(2) for j in range(2))
        return C if modulus is None else tuple(c % modulus for c in C)
    A, T = (1,0,0,1), (-3,-12,1,0)
    while n:
        if n & 1: A = mul(A,T)
        T = mul(T,T); n //= 2
    return A[0]+A[3]

def third(n, p=None):
    if p is None:
        a = 2**n + 6**n - recurrence(n)
        assert a % 11 == 0
        return a // 11
    return ((pow(2,n,p)+pow(6,n,p)-recurrence(n,p))*pow(11,-1,p)) % p

def second(n,p=None):
    if p is None: return (2**n+1)//3
    return (pow(2,n,p)+1)*pow(3,-1,p)%p

def leg(a,p):
    return {0:0,1:1,p-1:-1}[pow(a%p,(p-1)//2,p)]

def full(n,p):
    q=1
    while q*p<=n:q*=p
    a=[q%p]+[(q//gcd(q,k))*pow(k//gcd(q,k),-1,p)%p for k in range(1,n+1)]
    G=Poly.from_list([1]*n,x,modulus=p)
    A=Poly.from_list(a[::-1],x,modulus=p)
    return int(G.resultant(A))%p

if __name__ == '__main__':
    for n in range(3,200,2):
        assert third(n)%8==5 and second(n)%8==3
        G=Poly.from_list([1]*n,x)
        assert int(G.resultant(Poly(2*x*x+3*x+6,x)))==third(n)
    print('99 exact integer resultants and mod-8 pairs')
    cases=0
    for p in primerange(5,70):
        if p==11:continue
        for m,fun,den in [(2,second,2),(3,third,6)]:
            for n in range(m*p+(m*p%2==0),(m+1)*p,2):
                assert full(n,p)==fun(n,p)*pow(pow(den,-1,p),n-1,p)%p
                cases+=1
    print(cases,'full polynomial modular resultants in bands 2 and 3')
    ds=[3,5,7,13,17,19]
    products=[second(d*d)*third(d*d) for d in ds]
    for i,A in enumerate(products):
        assert all(gcd(A,B)==1 for B in products[:i])
    print(len(ds)*(len(ds)-1)//2,'pairwise coprime blocks')
    patterns={(-1,-1):0,(-1,1):0,(1,-1):0,(1,1):0}
    checks=0
    for p in primerange(5,1000):
        if p==11:continue
        for d in ds:
            if (2*d-3)*(4*d-7)%p==0:continue
            for e in [8,16,24]:
                q=p**e
                for m,a,b,fun in [(2,3,2,second),(3,7,4,third)]:
                    s=d+a*(q-1)//b;n=s*s
                    assert s%2==1 and m*q*q<=n<(m+1)*q*q
                    assert n%p!=0 and (n-d*d)%(p*p-1)==0
                    assert fun(n,p)==fun(d*d,p)
                    checks+=1
        pair=(leg(second(9,p),p),leg(third(9,p),p))
        if 0 not in pair: patterns[pair]+=1
    print(checks,'tower residue transfers; d=3 prime sign counts:',patterns)
