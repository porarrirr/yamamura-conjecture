from math import comb, gcd, isqrt
from fractions import Fraction
from itertools import combinations


def primes(N):
    return [p for p in range(2, N+1) if all(p % d for d in range(2, isqrt(p)+1))]


def layer(q, a):
    x = 1 << (q**(a-1))
    return (x**q + 1) // (x+1)


def private(q, a):
    return layer(q, a) // (3 if q == 3 else 1)


def factor_small(n):
    ans = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            ans[d] = ans.get(d, 0)+1
            n //= d
        d += 1
    if n > 1:
        ans[n] = ans.get(n, 0)+1
    return ans


def char(q, k, p):
    c = (pow(2, pow(q, 2*k, p-1), p)+1)*pow(3, -1, p)%p
    z = pow(c, (p-1)//2, p)
    return -1 if z == p-1 else z


def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def resultant(f, g, p):
    f, g = trim(f[:]), trim(g[:])
    ans = 1
    while len(g) > 1:
        if not f:
            return 0
        m, n = len(f)-1, len(g)-1
        if m < n:
            if m*n % 2:
                ans = -ans
            f, g = g, f
            continue
        r = f[:]
        inv = pow(g[-1], -1, p)
        while r and len(r) >= len(g):
            t, c = len(r)-len(g), r[-1]*inv%p
            for j, v in enumerate(g):
                r[t+j] = (r[t+j]-c*v)%p
            trim(r)
        if not r:
            return 0
        ans = ans * (-1 if m*n%2 else 1) * pow(g[-1], m-len(r)+1, p)%p
        f, g = g, r
    return ans*pow(g[0],len(f)-1,p)%p if g else 0


def run():
    qs = primes(31)[1:]
    items = [(q,a) for q in qs for a in range(1,4)]
    vals = {key: private(*key) for key in items}
    gaps = 0
    for q,a in items:
        b = layer(q,a)
        c = vals[q,a]
        if (q,a) != (3,1):
            assert isqrt(c)**2 != c
        assert gcd(c,q) == 1
        if a >= 2:
            x = 1 << q**(a-1)
            m = (q-1)//2
            P = sum((Fraction((-1)**j*comb(2*j,j),4**j)*x**(m-j) for j in range(m+1)), Fraction())
            assert P.denominator > 1
            assert (P-Fraction(2,x))**2 < b < (P+Fraction(2,x))**2
            assert P-Fraction(2,x) > P.numerator//P.denominator
            assert P+Fraction(2,x) < P.numerator//P.denominator+1
            gaps += 1
    for u,v in combinations(items,2):
        assert gcd(vals[u],vals[v]) == 1
    small = [(q,a) for q,a in items if q**a <= 125 and layer(q,a).bit_length() <= 42]
    order_checks = 0
    for q,a in small:
        fs = factor_small(vals[q,a])
        if (q,a) != (3,1):
            assert any(v%2 for v in fs.values())
        for p in fs:
            assert pow(-2,q**a,p)==1 and pow(-2,q**(a-1),p)!=1
            assert pow(2,q**a,p)==p-1
            order_checks += 1
    rank_checks = 0
    for q in qs:
        for k in (1,2):
            # a=4 included here separately; maximal layer is private.
            c = (2**(q**(2*k))+1)//3
            prod = 1
            for a in range(1,2*k+1):
                prod *= layer(q,a)
            assert prod == c
            assert c % 8 == 3
            rank_checks += 1
    cycle_checks = 0
    for q in (3,5,7,11):
        for p in primes(1000):
            if p<5:
                continue
            mod = p-1
            v=0
            while mod%q==0:
                v+=1;mod//=q
            K=max(1,(v+1)//2)
            r=pow(q,2*K,p-1)
            start=r
            T=0
            while True:
                T+=1;r=r*q*q%(p-1)
                if r==start:break
                assert T<=p-1
            for j in range(1,6):
                assert char(q,K+j,p)==char(q,K+j+T,p)
                cycle_checks+=1
    result_checks = 0
    for s in range(3,24,2):
        n=s*s
        for p in primes(100):
            if p<5 or p>n:continue
            Q=p
            while Q*p<=n:Q*=p
            if not 2*Q<=n<3*Q:continue
            a=[0]*(n+1)
            for i in range(1,n+1):
                j=i;v=1
                while j%p==0:j//=p;v*=p
                if v==Q:a[i]=pow(j,-1,p)
            expected=pow(2,-(n-1),p)*(pow(2,n,p)+1)*pow(3,-1,p)%p
            assert resultant([1]*n,a,p)==expected
            result_checks+=1
    print('layers',len(items),'gaps',gaps,'pairwise gcds',len(items)*(len(items)-1)//2,'private prime orders',order_checks,'telescoping',rank_checks,'cycle comparisons',cycle_checks,'full modular resultants',result_checks)


if __name__=='__main__':
    run()
