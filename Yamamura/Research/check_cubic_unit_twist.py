#!/usr/bin/env python3
"""Exact residue and stationary replay for the twisted conductor-109 cut."""
from itertools import product
from math import isqrt
from flint import nmod_poly as Poly

Q = 109
N = 327**2
P0 = 213859
LAB = [3] + [next(j for j in range(3) if pow(a, 36, Q) == pow(6, 36*j, Q))
             for a in range(1, Q)]
CS = [[a for a in range(1, Q) if LAB[a] == j] for j in range(3)]


def det(a):
    (b, c, d), (e, f, g), (h, i, j) = a
    return b*(f*j-g*i)-c*(e*j-g*h)+d*(e*i-f*h)


def field():
    assert LAB[2] == 0 and LAB[3] == 1
    table = {}
    for i, j in product(range(3), repeat=2):
        C = [sum(LAB[(k-a) % Q] == j for a in CS[i]) for k in range(Q)]
        assert all(all(C[k] == C[c[0]] for k in c) for c in CS)
        table[i, j] = [C[c[0]]-C[0] for c in CS]
    def mul(v):
        return [[sum(v[i]*table[i,j][k] for i in range(3))
                 for j in range(3)] for k in range(3)]
    def tr(v):
        M = mul(v)
        return sum(M[i][i] for i in range(3))
    assert det([[tr(table[i,j]) for j in range(3)] for i in range(3)]) == Q**2
    gamma = [-1,-1,0]
    assert abs(det(mul(gamma))) == 32
    points = [z for z in product((0,1), repeat=3) if sum(z) % 2 == 1 and
              all(sum(a*b for a,b in zip(z, v)) % 2 == z[i]*z[j]
                  for (i,j), v in table.items())]
    P = [next(z for z in points if z[j] == z[(j+1)%3]) for j in range(3)]
    assert len(set(P)) == 3
    tau = [(z[0]+z[1])%2 for z in P]
    assert tau == [0,1,1]
    return tuple(tau[j]^tau[(j+1)%3] for j in range(3))


def primes(M):
    b = bytearray(b'\1')*(M+1)
    b[:2] = b'\0\0'
    for j in range(2, isqrt(M)+1):
        if b[j]:
            b[j*j::j] = b'\0'*((M-j*j)//j+1)
    return [i for i,x in enumerate(b) if x]


def first_band():
    """Scan every split, odd, good p <= n/2; discard Q-free roots."""
    count = 0
    hits = []
    for p in primes(N//2):
        if p == 2 or N % p == 0 or LAB[p % Q] != 0:
            continue
        E = p
        while E*p <= N:
            E *= p
        H = Poly([pow(j,-1,p) for j in range(1,N//E+1)],p)
        count += 1
        if H.degree() < 1:
            continue
        X = Poly([0,1],p)
        S = H.gcd(X.pow_mod(N,H)-1)
        if S.degree() < 1:
            continue
        full = S
        S //= S.gcd(X.pow_mod(9,S)-1)
        if S.degree() < 1:
            continue
        assert S == full and S.degree() == 1
        root = -int(S[0]) % p
        order = next(d for d in (Q,3*Q,9*Q,Q*Q,3*Q*Q,N) if pow(root,d,p)==1)
        assert p == E and p % Q == 1
        hits.append((p,order,root))
    assert count == 1806
    assert hits == [(9811,981,761),(10247,109,6336)]
    return hits


def depth_one(p, d, root, E):
    M = p*p
    root = pow(root,p,M)
    assert pow(root,d,M)==1
    v = 0
    for j in range(N,0,-1):
        e,k = E,j
        while k%p == 0:
            k //= p
            e //= p
        v = (v*root+e*pow(k,-1,M))%M
    v = (v*root+E)%M
    assert v != 0 and v%p == 0
    return v//p


def embed(p, roots):
    """Return the oriented gamma and cyclotomic-unit contribution vectors."""
    w = next(y for r in range(2,p)
             if (y := pow(r,(p-1)//Q,p)) != 1)
    values = [pow(w,i,p) for i in range(Q)]
    eta = [sum(values[a] for a in c)%p for c in CS]
    gamma = [(-eta[j]-eta[(j+1)%3])%p for j in range(3)]
    U = []
    for c in CS:
        u = 1
        for a in c:
            if a < (Q+1)//2:
                u = u*values[(-a)%Q]*(1-values[3*a%Q])*pow((1-values[a])%p,-1,p)%p
        U.append(u)
    labels = [LAB[values.index(pow(root,d//Q,p))] for d,root in roots]
    def contributions(col):
        B = [col[j]*pow(col[(j+1)%3],-1,p)%p for j in range(3)]
        bits = [int(pow(b,(p-1)//2,p)==p-1) for b in B]
        return tuple(sum(bits[(j+l)%3] for l in labels)%2 for j in range(3))
    return contributions(gamma), contributions(U)


def exclusive_large_pair():
    roots = (168354,129298)
    assert P0 == 2*N+1 and P0 in primes(P0)
    assert 4*N in range(6*65536,7*65536)
    X = Poly([0,1],P0)
    F = Poly([1]+[pow(j,-1,P0) for j in range(1,N+1)],P0)
    G = (X**N-1)//(X-1)
    pair = (X-roots[0])*(X-roots[1])
    assert F.gcd(G) == pair
    assert int((G//pair).resultant(F)) == 47856
    d = 3*Q**2
    assert all(pow(x,d,P0)==1 and pow(x,d//3,P0)!=1 and pow(x,d//Q,P0)!=1
               for x in roots)
    digits = tuple(depth_one(P0,d,x,1) for x in roots)
    assert digits == (201986,60269)
    assert 47856*digits[0]*digits[1]%P0 == 174388
    assert pow(174388,(P0-1)//2,P0) == P0-1
    return embed(P0, [(d,x) for x in roots])


def additional_singletons():
    rows = [
        (136033, 327, 98470, 117963, (1,0,1), (0,1,1)),
        (190097, 11881, 41890, 52367, (1,0,1), (1,0,1)),
        (1069291, N, 816910, 793313, (0,0,0), (1,0,1)),
    ]
    ps = set(primes(rows[-1][0]))
    for p,d,r,digit,A,B in rows:
        assert p in ps and p > N
        assert pow(r,d,p) == 1
        assert all(pow(r,d//ell,p) != 1 for ell in (3,Q) if d%ell == 0)
        X = Poly([0,1],p)
        G = (X**N-1)//(X-1)
        F = Poly([1]+[pow(j,-1,p) for j in range(1,N+1)],p)
        assert F.gcd(G) == X-r
        assert depth_one(p,d,r,1) == digit
        assert embed(p,[(d,r)]) == (A,B)
    assert rows[-1][0] == 10*N+1
    return [(r[-2],r[-1]) for r in rows]


def add(a,b):
    return tuple(x^y for x,y in zip(a,b))


if __name__ == "__main__":
    tau = field()
    rows = first_band()
    assert [depth_one(p,d,r,p) for p,d,r in rows] == [3444,9882]
    low = [embed(p, [(d,r)]) for p,d,r in rows]
    assert low == [((1,0,1),(0,1,1)),((0,0,0),(1,1,0))]
    A0, B0 = exclusive_large_pair()
    assert A0 == B0 == (0,1,1)
    A = add(tau,add(add(low[0][0],low[1][0]),A0))
    B = add(add(low[0][1],low[1][1]),B0)
    assert A == (0,1,1) and B == (1,1,0)
    assert add(A,B) == (1,0,1)
    for a,b in additional_singletons():
        A, B = add(A,a), add(B,b)
    assert A == (0,1,1) and B == (1,0,1)
    assert add(A,B) == (1,1,0)
    print("PASS: 1806 low-prime checks, six exact columns, residual",A,B,add(A,B))
