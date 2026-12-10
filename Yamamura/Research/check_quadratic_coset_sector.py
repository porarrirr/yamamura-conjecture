#!/usr/bin/env python3
"""Exact quadratic cyclotomic cofactor certificate (python-flint 0.9.0)."""
from hashlib import sha256
from math import comb, gcd
import argparse

from flint import fmpq, fmpq_poly
from sympy import isprime, primerange


class QuadraticPolynomials:
    """Q(eta)[Y], eta^2+eta+w=0. Remainders only by monic divisors."""
    def __init__(self, w):
        self.w = w

    def p(self, u=0, v=0):
        return PairPoly(self, u, v)


class PairPoly:
    def __init__(self, F, u=0, v=0):
        self.F = F
        self.u = u if isinstance(u, fmpq_poly) else fmpq_poly(u if isinstance(u, list) else [u])
        self.v = v if isinstance(v, fmpq_poly) else fmpq_poly(v if isinstance(v, list) else [v])

    def coerce(self, x):
        return x if isinstance(x, PairPoly) else self.F.p(x)

    def __add__(self, b):
        b = self.coerce(b)
        return self.F.p(self.u + b.u, self.v + b.v)

    __radd__ = __add__

    def __neg__(self):
        return self.F.p(-self.u, -self.v)

    def __sub__(self, b):
        return self + -self.coerce(b)

    def __mul__(self, b):
        b = self.coerce(b)
        uv = self.v * b.v
        return self.F.p(self.u*b.u - uv*self.F.w, self.u*b.v+self.v*b.u-uv)

    __rmul__ = __mul__

    def __eq__(self, b):
        b = self.coerce(b)
        return self.u == b.u and self.v == b.v

    def __bool__(self):
        return bool(self.u) or bool(self.v)

    def degree(self):
        return max(self.u.degree(), self.v.degree())

    def coeff(self, i):
        return self.F.p(self.u[i], self.v[i])

    def conjugate(self):
        return self.F.p(self.u-self.v, -self.v)

    def derivative(self):
        return self.F.p(self.u.derivative(), self.v.derivative())

    def __mod__(self, b):
        # Reduce modulo the rational product first when it has smaller cost
        # than many high-degree long-division steps.
        assert b.coeff(b.degree()) == 1
        a = self
        if a.degree() >= 2*b.degree() and b.v:
            rational = b*b.conjugate()
            assert not rational.v
            a = self.F.p(a.u % rational.u, a.v % rational.u)
        for k in range(a.degree()-b.degree(), -1, -1):
            c = a.coeff(b.degree()+k)
            if c:
                a -= (b*c)*self.F.p([0]*k+[1])
        return a

    def pow_mod(self, e, g):
        a, b = self.F.p(1), self % g
        while e:
            if e & 1:
                a = (a*b) % g
            e //= 2
            if e:
                b = (b*b) % g
        return a


def quadratic_factor(j):
    """Expand over Z[C_j], then collapse the two quadratic period classes."""
    F = QuadraticPolynomials((j+1)//4)
    rr = {i*i % j for i in range(1, j)}
    nr = set(range(1, j)) - rr
    coeff = [[1]+[0]*(j-1)]
    for r in sorted(rr):
        out = [[0]*j for _ in range(len(coeff)+1)]
        for n, v in enumerate(coeff):
            for k, x in enumerate(v):
                out[n+1][k] += x
                out[n][(k+r) % j] -= x
        coeff = out
    cs = []
    for v in coeff:
        c, = {v[k] for k in rr}
        d, = {v[k] for k in nr}
        cs.append((v[0]-d, c-d))
    g = F.p([u for u, _ in cs], [v for _, v in cs])
    assert g.coeff(g.degree()) == 1 and g.coeff(0) == -1
    assert g*g.conjugate() == F.p([1]*j)
    return g


def jet_exact(j, m, g, depth=4):
    """Compute in characteristic zero. Inverses have only explicit denominators."""
    F = g.F
    x, zero, one = F.p([0,1]), F.p(), F.p(1)
    Y = x % g
    Yi = Y.pow_mod(j-1, g)
    Y1i = (F.p(list(range(j))) * fmpq(1,j)) % g
    Gpi = (g.conjugate() * (Y-1) * Y * fmpq(1,j)) % g
    assert (Y*Yi) % g == ((Y-1)*Y1i) % g == (g.derivative()*Gpi) % g == 1
    assert Y.pow_mod(m, g) == 1

    def mul(a,b,L):
        return [sum((a[h]*b[i-h] for h in range(i+1)
                     if h<len(a) and i-h<len(b)),zero) % g for i in range(L)]

    def div(a,b,bi,L):
        u = []
        assert (b[0]*bi) % g == 1
        for i in range(L):
            v = a[i]-sum((b[k]*u[i-k] for k in range(1,i+1) if k<len(b)),zero)
            u.append((v*bi)%g)
        return u

    def compose(f,L):
        a = [Y*comb(j,k) for k in range(L)]
        ans = [zero]*L
        for k in range(f.degree(),-1,-1):
            ans = mul(ans,a,L)
            ans[0] = (ans[0]+f.coeff(k)) % g
        return ans

    rhs = div([F.p(comb(j*m,k)) for k in range(1,depth+1)],
              [Y-1]+[Y*comb(j,k) for k in range(1,depth)],Y1i,depth)
    scale = fmpq(1,j*(j+1))
    u = []
    for i in range(1,depth+1):
        u.append((Y*rhs[i-1]*scale)%g)
        scale *= fmpq(i+1,j+i+1)
    q = compose(g,depth+1)
    assert not q[0]
    gi = (Yi*Gpi*fmpq(1,j)) % g
    assert (q[1]*gi) % g == 1
    power = j+1
    a,b = [one],q[1:]
    while power:
        if power & 1:
            a = mul(a,b,depth)
        power //= 2
        if power:
            b = mul(b,b,depth)
    w = div(u,a,gi.pow_mod(j+1,g),depth)

    v = zero
    gg,ggi = one,one
    for k in range(depth):
        c = ((w[k]-compose(v,k+1)[k])*ggi)%g
        v += gg*c
        gg *= g
        ggi = (ggi*gi)%g
    assert compose(v,depth) == w and v.degree()<depth*g.degree()
    return v


def reduction_control(j, m, g, v, p):
    from flint import nmod_poly
    from check_coset_cofactor_jets import cofactor_series
    def mod(q):
        return int(q.numerator)*pow(int(q.denominator),-1,p)%p
    def reduce(P,t):
        return nmod_poly([mod(P.u[i])+t*mod(P.v[i]) for i in range(P.degree()+1)],p)
    roots = [t for t in range(p) if (t*t+t+g.F.w)%p==0]
    assert len(roots)==2
    for t in roots:
        assert cofactor_series(j,m,reduce(g,t),4) == reduce(v,t)


def certificate(a, probe):
    k = a*a-2
    j = 2*k+1
    m = j*a*a
    n = j*m
    b = 1 << (n.bit_length()-1)
    assert isprime(j) and 6*b<=4*n<7*b
    limit = m - (j+1)*k
    assert limit==3*k+2<4*k
    g = quadratic_factor(j)
    v = jet_exact(j,m,g)
    h = 0
    records = []
    for i in range(limit+1,4*k):
        u,w = v.u[i],v.v[i]
        if u or w:
            norm = u*u-u*w+g.F.w*w*w
            assert norm
            h = gcd(h,int(norm.numerator))
            records.append((i,int(norm.numerator),int(norm.denominator)))
    assert h>0
    rough = h
    # Every prime p>n is automatically good for the explicit denominators.
    # Only very few factors are expected in the gcd; detect, don't assume.
    for r in primerange(2,min(n,rough)+1):
        while rough%r==0:
            rough//=r
        if rough==1:
            break
    assert rough==1
    reduction_control(j,m,g,v,probe)
    dg = sha256(repr(records).encode()).hexdigest()
    print(f"uniform sector n={n}, j={j}, f={k}, cofactor cap={limit}, "
          f"rows={len(records)}, norm gcd={h}, upper gcd={rough}, sha256={dg}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--second",action="store_true")
    args = ap.parse_args()
    certificate(5,55229)
    if args.second:
        certificate(11,6911701)


if __name__ == "__main__":
    main()
