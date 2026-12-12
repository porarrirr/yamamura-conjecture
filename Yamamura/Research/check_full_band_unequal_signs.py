#!/usr/bin/env python3
"""Exact third-digit full-band lifts and a locally square (-,+) site."""
from math import lcm, prod
from flint import nmod_poly


def reduce_mod(f, m):
    return nmod_poly(list(map(int, f)), m)


def polylog(s, f, m, k, weight):
    z = nmod_poly([0], m)
    a = nmod_poly([1], m)
    for j in range(1, k + 1):
        a = a * s % f
        z += pow(j, -weight, m) * a
    return z


def digit_lift(p, z, f, t, g):
    """Precision p**3, z the Teichmüller lift at stride p**(nu-2)."""
    m = p**3
    y = z.pow_mod(p, f)
    x = y.pow_mod(p, f)
    A = sum(x.pow_mod(a, f) for a in range(p - 1))
    C = sum(a * x.pow_mod(a, f) for a in range(p - 1))
    T = x.pow_mod(p - 1, f)
    return (
        polylog(x, f, m, p - 1, 1)
        + p*A*polylog(y, f, m, p - 1, 1)
        - p*p*C*polylog(y, f, m, p - 1, 2)
        + p*T*polylog(y, f, m, t, 1)
        + p*p*T*polylog(y, f, m, t, 2)
        + p*p*T*y.pow_mod(t, f)*polylog(z, f, m, g, 1)
    ) % f


def direct_lifts(p, z, f, targets):
    m = p**3
    v = nmod_poly([1], m)
    value = nmod_poly([0], m)
    out = {}
    for j in range(1, max(targets) + 1):
        v = v*z % f
        a, K = j, p*p
        while a % p == 0:
            a //= p
            K //= p
        value += K*pow(a, -1, m)*v
        if j in targets:
            out[j] = value
    return out


def field_controls():
    count = 0
    for p, coeffs in ((59,[55,1]), (11,[1,1,1]), (61,[1,16,1]), (97,[1,18,1])):
        F = nmod_poly(coeffs, p)
        assert F.factor()[1] == [(F,1)]
        d = F.degree()
        x = nmod_poly([0, 1], p) % F
        assert not polylog(x, F, p, p-1, 1)
        m = p**3
        G = reduce_mod(F, m)
        wx = reduce_mod(x, m).pow_mod(p**(2*d), G)
        wy = wx.pow_mod(p**(d-1), G)
        wz = wy.pow_mod(p**(d-1), G)
        assert wz.pow_mod(p*p, G) == wx
        S = polylog(wx, G, m, p-1, 1)
        D = polylog(wx, G, m, p-1, 2)
        L = polylog(wx, G, m, p-1, 3)
        wi = wx.pow_mod(p**d-2, G)
        assert wx*wi % G == 1
        assert (S+wx.pow_mod(p,G)*polylog(wi,G,m,p-1,1)+p*D+p*p*L) % G == 0
        diff=(D-wx.pow_mod(p,G)*polylog(wi,G,m,p-1,2)+2*p*L) % G
        assert not reduce_mod(diff,p*p)
        digits = (0,1,p//2,p-1)
        expected = {(p-1)*p*p+t*p+g: digit_lift(p,wz,G,t,g) for t in digits for g in digits}
        assert direct_lifts(p,wz,G,expected) == expected
        count += len(expected)
    print(f"{count} independent three-digit controls (including unramified quadratic fields)")


def top_power(n, p):
    lo, hi = 0, 1
    while p**hi <= n:
        hi *= 2
    while hi - lo > 1:
        mid = (lo+hi)//2
        if p**mid <= n:
            lo = mid
        else:
            hi = mid
    return lo, p**lo


def harmonic(p, b):
    return nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)], p)


def character(u, p):
    u %= p
    assert u
    return 1 if pow(u,(p-1)//2,p) == 1 else -1


def p83_angles():
    p, m = 83, 83**3
    roots = (9,75,37,31)
    assert roots[1] == (1-roots[0]) % p
    assert roots[0]*roots[2]%p == roots[1]*roots[3]%p == 1
    seeds, words, at64 = [], [], []
    for r in roots:
        F = nmod_poly([-r,1], m)
        w = nmod_poly([pow(r,p*p,m)], m)
        assert w.pow_mod(p,F) == w
        positions = {(p-1)*p*p+64*p+g for g in (0,33)}
        exact = direct_lifts(p,w,F,positions)
        assert exact == {k: digit_lift(p,w,F,64,k%p) for k in positions}
        S = int(polylog(w,F,m,p-1,1)[0])
        assert S%p == 0
        seeds.append(S//p%p)
        words.append(tuple((S//p+int(polylog(w,F,m,t,1)[0]))%p for t in range(p)))
        at64.append(tuple(int(digit_lift(p,w,F,64,g)[0]) for g in range(p)))
    assert [t for t,vs in enumerate(zip(*words)) if vs.count(0)>=2] == [64]
    assert tuple(v[64] for v in words) == (0,23,33,0)
    assert [[g for g,u in enumerate(at64[i]) if u==0] for i in (0,3)] == [[],[8]]
    print("83 second digits: sole double zero t=64; at the third digit only g=8 can deepen either orbit")
    return roots, at64


def unit83(n, roots, at64):
    p=83
    nu,P=top_power(n,p)
    B2=1<<(n.bit_length()-1)
    assert 6*B2<4*n<7*B2
    assert n%p and nu>=3 and n//P==82 and n//(P//p)%p==64
    g=n//(P//p**2)%p
    X=nmod_poly([0,1],p)
    H=harmonic(p,p-1)
    c=int(H.leading_coefficient())
    B=H*pow(c,-1,p)
    J=prod(X-r for r in roots)
    K=(X-1)*J*B
    M=p*(p**22-1)
    assert X.pow_mod(M,K//X)==1
    r=n%M+M
    assert H.gcd(X.pow_mod(r,H)-1)==(X-1)*J
    Q,rem=divmod(X.pow_mod(r,K)-1,(X-1)*J)
    assert not rem
    R=int(B.resultant(Q))*pow(c,r-1-J.degree(),p)%p
    depths=(2,1,1,2)
    a=tuple(seq[g]//p**d%p for seq,d in zip(at64,depths))
    assert all(a)
    U=R*prod(a)%p
    assert character(U,p)==1
    h=character(-a[1]*a[2],p)
    ratio=character((1-roots[1])*(1-roots[2]),p)
    assert (h,h*ratio)==(-1,1)
    return nu,g,R,a,U


def no_contact_witness(n,p):
    _,P=top_power(n,p)
    X=nmod_poly([0,1],p)
    H=harmonic(p,n//P)
    c=int(H.leading_coefficient())
    B=H*pow(c,-1,p)
    M=p*lcm(*(p**f.degree()-1 for f,e in H.factor()[1] if f!=X))
    K=(X-1)*B
    assert X.pow_mod(M,K//X)==1
    r=n%M+M
    assert H.gcd(X.pow_mod(r,H)-1)==1
    Q,rem=divmod(X.pow_mod(r,K)-1,X-1)
    assert not rem
    U=int(B.resultant(Q))*pow(c,r-1,p)%p
    return U


if __name__=="__main__":
    field_controls()
    roots,at64=p83_angles()
    n=(41*95941603)**2
    assert unit83(n,roots,at64)==(9,0,49,(67,23,33,24),51)
    assert no_contact_witness(n,7)==3
    print("strict Q3 (41*95941603)^2: p=83 square and (-,+), p=7 nonsquare")
    n=41**925498
    assert unit83(n,roots,at64)==(777783,33,1,(71,23,33,14),59)
    assert no_contact_witness(n,19)==10
    print("strict Q3 41^925498: p=83 square and (-,+), p=19 nonsquare")
