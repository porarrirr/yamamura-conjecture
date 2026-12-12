"""Exact coefficient projections for a safe-prime lower packet (stdlib only)."""
from math import gcd, lcm


def prime(n):
    if n < 2:
        return False
    d = 2
    while d*d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def conv(a, b, m):
    q = len(a)
    return [sum(a[i]*b[(j-i) % q] for i in range(q)) % m for j in range(q)]


def chi(q):
    squares = {i*i % q for i in range(1, q)}
    return [0] + [1 if i in squares else -1 for i in range(1, q)]


def folds(q, p, k):
    n = q*q
    m = p**k
    a = [0]*q
    a[0] = 1
    for i in range(1, n+1):
        a[i % q] += pow(i, -1, m)
    h = (p-n)//2
    b = [a[(j+h) % q] % m for j in range(q)]
    e = [(b[j]+b[-j % q]) % m for j in range(q)]
    d = [(b[j]-b[-j % q]) % m for j in range(q)]
    return e, d


def short(q, p):
    g = p-q*q
    h = g//2
    e = [0]*q
    for j in (h, -h):
        e[j % q] += 1
    e[0] += 2*pow(h, -1, p)
    for i in range(1, h):
        v = pow(i, -1, p) + pow(g-i, -1, p)
        for j in (h-i, i-h):
            e[j % q] += v
    return e


def depth(a, p, cap):
    v = 0
    while v < cap and all(x % p == 0 for x in a):
        a = [x//p for x in a]
        v += 1
    return v


def projected(q, p, k, e, d, t=None):
    m = p**k
    # Called only at the small replay primes.
    if t is None:
        t = next(t for t in range(1, p) if (t*t+q) % p == 0)
        for j in range(1, k):
            pj = p**j
            t += pj*(-((t*t+q)//pj)*pow(2*t, -1, p) % p)
    assert (t*t+q) % m == 0
    je = conv(chi(q), e, m)
    return [depth([(t*x+sign*y) % m for x,y in zip(d,je)],p,k)
            for sign in (1,-1)]


def rem(a,b,p):
    a = a.copy()
    while len(a) >= len(b):
        c = a[-1]*pow(b[-1],-1,p) % p
        for i, bi in enumerate(b):
            a[len(a)-len(b)+i] = (a[len(a)-len(b)+i]-c*bi) % p
        while a and not a[-1]:
            a.pop()
    return a


def gcd_degree(a,b,p):
    while b:
        a,b = b,rem(a,b,p)
    return len(a)-1


def full_gcd(q,p):
    n = q*q
    return gcd_degree([1]*n,[1]+[pow(i,-1,p) for i in range(1,n+1)],p)


def signed(a):
    q = len(a)
    return ([a[j]+a[-j % q] for j in range(q)],
            [a[j]-a[-j % q] for j in range(q)])


def raw_conv(a, b):
    q = len(a)
    return [sum(a[i]*b[(j-i) % q] for i in range(q)) for j in range(q)]


def exact_gram(q, n):
    l = lcm(*range(1, n+1))
    a = [l]+[0]*(q-1)
    for i in range(1,n+1):
        a[i % q] += l//i
    e,d = signed(a)
    b = raw_conv(chi(q),e)
    h = (q-1)//2
    diagonal = [q*d[i]**2+b[i]**2 for i in range(1,h+1)]
    g = gcd(*(q*d[i]*d[j]+b[i]*b[j]
              for i in range(1,h+1) for j in range(i,h+1)))
    return gcd(*diagonal),g,gcd(*diagonal[:2])


def two_content():
    # Check the mod-4 argument for arbitrary even perturbations of a monomial.
    rows = 0
    for q in (7,11,19,23,31,47,59,67,83,103):
        c = chi(q)
        assert raw_conv(c,c) == [1-q]+[1]*(q-1)
        for r in range(1,q):
            i = next(i for i in range(1,q) if c[(i-r)%q]==c[(i+r)%q]!=0)
            for a in (1,3):
                v = [2*((5*j*j+3*j+r) % 7 % 2) for j in range(q)]
                v[r] += a
                e,d = signed(v)
                b = conv(c,e,4)
                assert all((x-y)%2==0 for x,y in zip(b,d))
                assert (q*d[r]*d[i]+b[r]*b[i]) % 4 == 2
                rows += 1
    return rows


def main():
    rows = 0
    for q in (7,11,23,47,59,83):
        r = (q-1)//2
        j = chi(q)
        for p in range(q*q+2, q*q+min(1000, 8*q), 2):
            if not prime(p) or pow(p,r,q)!=1 or p % q == 1:
                continue
            e,d = folds(q,p,2)
            assert conv(j,e,p) == conv(j,short(q,p),p)
            assert projected(q,p,2,e,d) == [0,0]
            a = [1]+[0]*(q-1)
            for i in range(1,q*q+1):
                a[i%q] = (a[i%q]+pow(i,-1,p)) % p
            while a and not a[-1]:
                a.pop()
            assert gcd_degree([1]*q,a,p) == 0
            rows += 1
    for q,s in ((7,7),(7,21),(11,11),(23,23),(47,47),(59,59),(83,83)):
        gd,g,first = exact_gram(q,s*s)
        assert (gd,g) == (4,2)
        if q == 7:
            assert first == 4
    # One-coordinate candidate is not a correctly oriented orbit.
    q,p = 7,277
    e,d = folds(q,p,2)
    b = conv(chi(q),e,p)
    assert [(-q*d[i]**2-b[i]**2)%p for i in (1,2)] == [0,276]
    assert full_gcd(q,p)==0
    # Positive two-orbit nonsquare valuation control (not strict Q3).
    q,p = 3,3137311
    assert prime(p) and exact_gram(q,9)[:2] == (4*p,4*p)
    assert projected(q,p,2,*folds(q,p,2),4818653052558)==[1,0]
    assert full_gcd(q,p)==1
    # Failure of using the two-sector minimum for a completely split sector.
    q,p = 7,88725463
    assert prime(p) and p % q == 1
    assert projected(q,p,2,*folds(q,p,2),2279470984868470)==[0,0]
    assert full_gcd(q,p)==1
    a = [1]+[0]*6
    m = p*p
    for i in range(1,50):
        a[i%7] = (a[i%7]+pow(i,-1,m)) % m
    # Unique singular split root at p, independently lift its seventh-order root.
    from sympy import nthroot_mod
    roots = [int(x) for x in nthroot_mod(1,7,p,all_roots=True) if x!=1]
    zero = [x for x in roots if sum(c*pow(x,i,p) for i,c in enumerate(a))%p==0]
    assert len(zero)==1
    x = zero[0]
    x += p*(-((pow(x,7,m)-1)//p)*pow(7*x**6,-1,p) % p)
    v = sum(c*pow(x,i,m) for i,c in enumerate(a)) % m
    assert v%p == 0 and v!=0
    assert rows == 98
    print(f"{rows} actual rows; 7 exact global Gram cuts; {two_content()} mod-4 rows; "
          "one-row failure and two depth-one controls")


if __name__ == "__main__":
    main()
