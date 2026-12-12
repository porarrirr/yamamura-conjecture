"""Exact finite controls for the critical-value shift envelope (stdlib only)."""
from collections import defaultdict
from math import isqrt
from itertools import product


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p) + 1))


def rows(q, p, z):
    n = q*q
    assert prime(q) and prime(p) and p > n and pow(z, n, p) == 1 and pow(z, q, p) != 1
    m = p*p
    inv = [0] + [pow(i, -1, m) for i in range(1, n+1)]
    out = defaultdict(list)
    for j in range(1, n):
        x = pow(z, j, p)
        assert pow(x, n, p) == 1 and x != 1
        v = 0
        for i in range(n, 0, -1):
            v = (v*x + inv[i]) % m
        v = v*x % m
        out[v % p].append((j, x, v))
    return out


def cross(q, rs):
    return {k: v for k, v in rs.items() if any(j % q == 0 for j, _, _ in v) and any(j % q for j, _, _ in v)}


def quadratic_controls(q, p, z, k, expected_A, expected_good):
    rs = rows(q, p, z)
    pair = rs[k]
    assert len(pair) == 2 and len(cross(q, {k: pair})) == 1
    A = 1
    for r, vs in rs.items():
        if r != k:
            A = A * pow((r-k) % p, len(vs), p) % p
    assert A == expected_A
    c0 = (-k) % p
    a, b = [(c0+v)//p % p for _, _, v in pair]
    good = []
    for t in range(p):
        u = A*(t+a)*(t+b) % p
        if u and pow(u, (p-1)//2, p) == 1:
            good.append(t)
    assert len(good) == expected_good
    assert len(good) == ((p-1 if pow(A,(p-1)//2,p)==1 else 0) if a==b else (p-2-(1 if pow(A,(p-1)//2,p)==1 else -1))//2)
    print('single pair:',q,p,'rows',pair,'A',A,'good',len(good),'first c',c0+p*good[0])
    return rs, good


def strict():
    q,p,z = 29,10093,4096
    rs = rows(q,p,z)
    both = cross(q,rs)
    assert set(both) == {2901,1713,1125,685}
    for ls in both.values():
        assert len(ls)==2 and ls[0][2] != ls[1][2]
    assert sum(sum(j%q==0 for j,_,_ in ls)*sum(j%q!=0 for j,_,_ in ls) for ls in both.values())==4
    # Every integer shift can meet at most one cross disk. In that disk
    # both values cannot vanish mod p^2, so the common valuation is <=1.
    c = -2901
    assert all((c+v)%p == 0 for _,_,v in both[2901])
    print('strict: n=841, p=10093, cross index v=4, exact envelope=1')


def finite_star_controls():
    # Test finite truncations of the split formula on all multisets of
    # sizes 1 and 2 modulo 9 (including repeated and coinciding centers).
    def v(x): return 2 if x%9==0 else int(x%3==0)
    lists=[(i,) for i in range(9)] + list(product(range(9),repeat=2))
    count=0
    for A in lists:
        for B in lists:
            lhs=max(min(sum(v(c+a) for a in A),sum(v(c+b) for b in B)) for c in range(9))
            rhs=max(min(sum(v(a-x) for a in A),sum(v(b-x) for b in B)) for x in A+B)
            assert lhs==rhs
            count+=1
    print('finite star controls:',count)


if __name__=='__main__':
    rs,good=quadratic_controls(5,151,148,87,16,150)
    assert 0 in good and rs[87]==[(6,125,4466),(10,8,4466)]
    quadratic_controls(7,197,16,163,152,98)
    strict()
    finite_star_controls()
