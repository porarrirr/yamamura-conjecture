#!/usr/bin/env python3
"""Memory-bounded exact relative collision jets, building on #755."""
from argparse import ArgumentParser
from math import lcm
from time import monotonic
import os

from flint import fmpz, fmpz_poly, fmpz_mat
from sympy import Symbol, cyclotomic_poly, divisors, factorint, isprime, primerange, primitive_root


class Packet:
    def __init__(self, d):
        self.d = d
        self.factors = {int(q): int(e) for q,e in factorint(d).items()}
        self.phi = fmpz_poly(list(map(int, reversed(
            cyclotomic_poly(d, Symbol('x'), polys=True).all_coeffs()))))
        if len(self.factors) == 1:
            self.q = next(iter(self.factors))
            self.r = d//self.q
        else:
            self.q, self.r = 0, 0

    def reduce(self, P):
        if P.degree() < self.phi.degree():
            return P
        d = self.d
        v = P.coeffs()
        if len(v) > d:
            for i in range(d, len(v)):
                v[i % d] += v[i]
            del v[d:]
        if self.r:
            v += [0]*(d-len(v))
            D = d-self.r
            for i in range(self.r):
                a = v[D+i]
                if a:
                    for j in range(0, D, self.r):
                        v[j+i] -= a
            return fmpz_poly(v[:D])
        return fmpz_poly(v) % self.phi

    def mul_reduce(self, A, B):
        if A.is_zero() or B.is_zero():
            return fmpz_poly()
        bits=A.height_bits()+B.height_bits()+24
        # Bound the two blocked operands' total coefficient packing;
        # FLINT may need additional workspace on each bounded product.
        cap=int(os.environ.get("YAMAMURA_JET_BLOCK_BYTES", "33554432"))
        if (A.length()+B.length())*bits <= 8*cap:
            return self.reduce(A*B)
        size=max(8,(4*cap)//bits)
        v=[fmpz(0)]*self.d
        for i in range(0,A.length(),size):
            u=fmpz_poly([A[r] for r in range(i,min(i+size,A.length()))])
            if u.is_zero():
                continue
            for j in range(0,B.length(),size):
                w=fmpz_poly([B[r] for r in range(j,min(j+size,B.length()))])
                if w.is_zero():
                    continue
                for k,c in enumerate((u*w).coeffs()):
                    v[(i+j+k)%self.d]+=c
        return self.reduce(fmpz_poly(v))

    def mul(self, A, B):
        a=self.mul_reduce(A[0],B[0])
        b=self.mul_reduce(A[0],B[1])
        c=self.mul_reduce(A[1],B[0])
        return a,b+c

    def translate(self, A, a):
        def tr(P):
            if P.degree() < 1:
                return P
            v = [0]*self.d
            for i,c in enumerate(P.coeffs()):
                v[i*a % self.d] = c
            return self.reduce(fmpz_poly(v))
        return tr(A[0]), tr(A[1])

    def orbit(self, A, a, n):
        if n == 1:
            return A
        k = n//2
        H = self.orbit(A, a, k)
        P = self.mul(H, self.translate(H, pow(a, k, self.d)))
        if n & 1:
            P = self.mul(P, self.translate(A, pow(a, n-1, self.d)))
        return P


def descend(P, q):
    c = P.coeffs()
    assert all(a == 0 for i,a in enumerate(c) if i % q)
    return fmpz_poly(c[::q])


def relative_constant_channel(R, P, q):
    """Form just the zero channel of the final subgroup product."""
    d=R.d; h=q//2; g=1+d//q
    low=Packet(d//q)
    half=R.orbit(P,g,h)
    if d>3000: print("relative half ready",d,h,flush=True)
    more=R.mul(half,R.translate(P,pow(g,h,d)))
    if d>3000: print("relative second half ready",d,h+1,flush=True)
    right=R.translate(more,pow(g,h,d))
    del more
    width=low.phi.degree()
    Y=fmpz_poly([0,1])

    def row(F,a):
        D=min(width,(F.degree()+q-a)//q)
        return fmpz_poly([F[a+j*q] for j in range(max(D,0))])

    A,B=fmpz_poly(),fmpz_poly()
    for a in range(q):
        c=(-a)%q
        f0,f1=(row(x,a) for x in half)
        g0,g1=(row(x,c) for x in right)
        u=f0*g0; v=f0*g1+f1*g0
        if a:
            u*=Y;v*=Y
        A+=low.reduce(u)
        B+=low.reduce(v)
    if d<=125:
        full=R.orbit(P,g,q)
        assert (A,B)==(descend(full[0],q),descend(full[1],q))
    if d>3000: print("relative contraction ready",d,flush=True)
    return A,B


def exact_norm_dual(d, A, B):
    """Norm of A+epsilon B, epsilon²=0."""
    R = Packet(d)
    P = R.reduce(A), R.reduce(B)
    for q,e in R.factors.items():
        if e > 1:
            # The generator 1+d/q fixes X^q and has order q.
            A,B = relative_constant_channel(R,P,q)
            return exact_norm_dual(d//q,A,B)
    for q in R.factors:
        s = d//q
        u = int(primitive_root(q))
        # u modulo q and 1 on the coprime complementary components.
        a = 1+s*((u-1)*pow(s,-1,q) % q)
        P = R.orbit(P, a, q-1)
    assert P[0].degree() <= 0 and P[1].degree() <= 0
    return P[0][0], P[1][0]


def folded(n, d, L):
    c = [0]*d
    c[0] = L
    for i in range(1,n+1):
        c[i%d] += L//i
    return fmpz_poly(c)


def exact_collision(n, quiet=False, packet_cut=False):
    L = lcm(*range(1,n+1))
    W,J = fmpz(1),fmpz(0)
    packets = []
    for d in map(int, divisors(n)):
        if d == 1:
            continue
        t = monotonic()
        u,v = exact_norm_dual(d, folded(n,d,L), fmpz_poly([1]))
        assert u > 0
        if not quiet:
            print("conductor",d,"norm bits",u.bit_length(),"derivative bits",v.bit_length(),
                  "internal gcd",u.gcd(v),"seconds",round(monotonic()-t,3),flush=True)
        W,J = W*u, J*u+W*v
        if packet_cut:
            packets.append((d,u))
    G = W.gcd(J)
    M = W
    while (g := G.gcd(M)) != 1:
        M //= g
    if not quiet:
        print("n",n,"collision content",G,"isolated part square",M.is_square(),flush=True)
    if packet_cut:
        assert G==1
        exact_lows = {1681: {41: [(83,1)]}, 3249: {19: [(229,1)]},
                      3481: {59: [(827,1)]}, 6561: {243: [(487,1)]}}
        low=tuple(map(int,primerange(2,n+1)))
        for d,part in packets:
            factors=[]
            for p in low:
                if part%p:
                    continue
                e=0
                while part%p==0:
                    part//=p
                    e+=1
                assert p%d==1 and n%p
                factors.append((p,e))
            if n in exact_lows:
                assert factors == exact_lows[n].get(d,[])
                assert not part.is_square()
            print("private packet",d,"low",factors,"above square",part.is_square(),flush=True)
    return W,J,G,M.is_square()


def direct_pencil(n):
    G = fmpz_poly([1]*n)
    A = folded(n,n,lcm(*range(1,n+1))) % G
    curr = -A
    cols = []
    for _ in range(n-1):
        c = curr.coeffs()
        cols.append(c+[0]*(n-1-len(c)))
        curr = (curr*fmpz_poly([0,1])) % G
    R = fmpz_mat(list(map(list,zip(*cols)))).charpoly()
    return R[0],R[1]


def split_controls(n, W, J, tests=2):
    # Independent direct polynomial evaluations and univariate product rule
    # in completely split finite fields. Never uses the relative norm tower.
    L = lcm(*range(1,n+1))
    count=0
    for k in range(2,10000,2):
        p=k*n+1
        if not isprime(p):
            continue
        r=pow(int(primitive_root(p)),k,p)
        coeff=[L%p]+[(L//j)%p for j in range(1,n+1)]
        a,b=1,0
        x=r
        for _ in range(n-1):
            y=0
            for c in reversed(coeff):
                y=(y*x+c)%p
            a,b=a*y%p,(b*y+a)%p
            x=x*r%p
        assert x==1
        assert (a,b)==(int(W%p),int(J%p))
        print("independent direct split evaluation", n,p,a,b,flush=True)
        count+=1
        if count==tests:
            return
    assert False, "not enough split prime controls"


if __name__ == "__main__":
    args = ArgumentParser()
    args.add_argument("n", type=int, nargs="*")
    args.add_argument("--verify-split", action="store_true")
    args.add_argument("--packet-cut", action="store_true")
    o = args.parse_args()
    if not o.n:
        for n in (9,15,25,27,45,49,75,81):
            assert exact_collision(n,True)[:2] == direct_pencil(n)
        print("8 independent complete critical pencils passed")
    for n in o.n:
        W,J,_,_ = exact_collision(n,packet_cut=o.packet_cut)
        if o.verify_split:
            split_controls(n,W,J)

