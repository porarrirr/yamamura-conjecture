#!/usr/bin/env python3
"""Finite-field checks of the exact odd-depth Hasse sign decomposition."""
from itertools import product
from random import Random
from flint import nmod_poly as P


def chi(a, p):
    a = int(a) % p
    assert a
    return 1 if pow(a, (p-1)//2, p) == 1 else -1


def monic_reverse(g, p):
    return P(list(g)[::-1], p) * pow(int(g[0]), -1, p)


def sign_prefactor(g):
    d = g.degree()
    return -1 if d*(d-1)//2 % 2 else 1


def disc(g, p):
    return (sign_prefactor(g)*int(g.resultant(g.derivative()))) % p if g.degree() else 1


def prefactor(g, p):
    return chi(sign_prefactor(g)*disc(g, p)*int(g(1)), p)


def trace_polynomial(g, p):
    """Return ∏(Y−(z+z⁻¹)) over the roots of g, with multiplicity."""
    Y = P([0,1],p)
    k = g.degree()
    a = g*monic_reverse(g,p)
    ans = P([int(a[k])],p)
    old,cur = P([2],p),Y
    for j in range(1,k+1):
        ans += int(a[k+j])*cur
        old,cur = cur,Y*cur-old
    assert ans.degree()==k and int(ans[k])==1
    return ans


def unoriented(g,p):
    Q = trace_polynomial(g,p)
    T = Q.gcd(Q.derivative())
    R,E = divmod(Q,T**2)
    assert E.is_zero()
    return R


def decompose(g, p):
    h = g.gcd(monic_reverse(g, p))
    c = g//h
    assert h.degree() % 2 == 0
    assert monic_reverse(h, p) == h and c.gcd(monic_reverse(c, p)).degree() == 0
    assert chi(h(-1), p) == 1
    assert chi(int(h(1))*disc(h, p)*(-1)**(h.degree()//2), p) == 1
    assert prefactor(g, p) == prefactor(c, p)
    if p%4==1:
        R=unoriented(g,p)
        assert R==trace_polynomial(c,p)
        assert chi(disc(R,p),p)==chi(disc(c,p),p)
        quartic=pow((-1)**R.degree()*int(R(2)),(p-1)//4,p)
        assert quartic%p==chi(c(1),p)%p
    return h, c


def exact_checks():
    rng = Random(43317)
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
              61, 67, 71, 73, 79, 83, 89, 97, 101)
    counts = [0,0,0,0,0]
    for n,p in product((9, 21, 25, 27, 49, 63, 81, 121, 147, 169, 225),primes):
        if n%p == 0:
            continue
        X = P([0,1],p)
        G = (X**n-1)//(X-1)
        fs = [f for f,int_exp in G.factor()[1] if int_exp == 1]
        assert sum(f.degree() for f in fs)==n-1
        masklist = [tuple(1 for f in fs), tuple(0 for f in fs)]
        masklist += [tuple(int(i==j) for j,f in enumerate(fs)) for i in range(len(fs))]
        masklist += [tuple(rng.randrange(2) for f in fs) for _ in range(12)]
        power = 1
        odd_inverter = False
        for odd_k in range(1,2*n+1,2):
            power=pow(p,odd_k,n)
            if power==n-1:
                odd_inverter=True
                break
        for mask in masklist:
            g=P([1],p)
            for f,m in zip(fs,mask):
                if m:g*=f
            h,c=decompose(g,p)
            counts[0]+=1
            counts[4]+=int(p%4==1)
            counts[1]+=int(h.degree()>0 and c.degree()>0)
            if odd_inverter and p%4==3:
                assert c.degree()==0 and chi(g(1),p)==1
                counts[2]+=1
            if odd_inverter and p%4==1:
                assert c.degree()==0 and chi(g(1),p)==(-1)**sum(mask)
                counts[3]+=1
    for n,p,expected in ((25,3,-1),(49,5,-1),(49,3,1)):
        X=P([0,1],p)
        q=round(n**0.5)
        primitive=(X**n-1)//(X**q-1)
        f=primitive.factor()[1][0][0]
        assert monic_reverse(f,p)==f and chi(f(1),p)==expected
    # A local algebra model: at (n,p)=(49,3), use odd depth on
    # Phi_7 and even depth on Phi_49, with nonsquare norms on both.
    # Surjectivity of finite-field norms realizes the chosen units.
    X=P([0,1],3)
    g=(X**7-1)//(X-1)
    even=(X**49-1)//(X**7-1)
    assert len(g.factor()[1])==len(even.factor()[1])==1
    assert (g.degree()+2*even.degree())%2==0
    total_unit=2*2
    assert chi(total_unit,3)==1 and decompose(g,3)[1].degree()==0
    assert chi(2,3)*prefactor(g,3)==-1 and chi(g(1),3)==1
    print('synthetic locally square neutral-sector signs',(-1,-1))
    x = P([0,1],7)
    c,d = x-2,x-4
    assert unoriented(c,7)==unoriented(d,7)
    assert chi(c(1),7)==-chi(d(1),7)
    print('trace orientation countercontrol p=7, roots 2 and 4')
    print('exact finite-field subsets / mixed / odd inverter p=3,1 mod 4 / quartic checks',*counts)


def actual_split(n,p):
    """Independently detect odd depths in three actual split collision examples."""
    sofar=1
    while sofar*p<=n: sofar*=p
    def harmonic_eval(root,mod):
        total=sofar % mod
        v=1
        for j in range(1,n+1):
            v=v*root%mod
            z=j
            s=sofar
            while z%p==0:z//=p;s//=p
            total=(total+s*pow(z,-1,mod)*v)%mod
        return total
    orders=[]
    X=P([0,1],p)
    A = P([0]+[pow(j,-1,p) for j in range(1,n//sofar+1)],p) if sofar>1 else P([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    support=A.gcd(X.pow_mod(n,A)-1)
    for x in range(2,p):
        if not support(x):
            r=pow(x,p,p*p)
            assert pow(r,n,p*p)==1
            assert harmonic_eval(r,p*p)%p==0
            assert harmonic_eval(r,p*p)
            orders.append(x)
    g=P([1],p)
    for x in orders:g*=X-x
    h,c=decompose(g,p)
    if not support(1):support=support//(X-1)
    assert support==g
    return orders,h.degree(),c.degree(),chi(g(1),p)


if __name__=='__main__':
    exact_checks()
    for n,p,want in ((25,31,([2,4],0,2,-1)),
                     (231**2,43,([15,35],0,2,-1)),
                     (237**2,1423,([1054,1205],0,2,-1))):
        ans=actual_split(n,p)
        assert ans==want,(n,p,ans)
        print('actual',n,p,ans)
