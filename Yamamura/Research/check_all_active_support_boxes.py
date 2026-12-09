"""Exact controls for all-active actual support-block character boxes."""
from itertools import product
from math import prod
from sympy import Poly, cyclotomic_poly, isprime, symbols


def bit(v, p):
    v %= p
    assert v != 0
    t = pow(v, (p - 1) // 2, p)
    assert t in (1, p - 1)
    return int(t != 1)


def f(x, p):
    return bit((pow(-2, x, p) - 1) * pow(-3, -1, p), p)


def signs(xs, r, p):
    vals = [0] * (1 << len(xs))
    for mask in range(len(vals)):
        vals[mask] = f(prod(x for i, x in enumerate(xs) if mask >> i & 1) % r, p)
    for i in range(len(xs)):
        for mask in range(len(vals)):
            if mask >> i & 1:
                vals[mask] ^= vals[mask ^ (1 << i)]
    return vals


def expected(mask, j):
    return int(bin(mask).count("1") == 1 or
               (bin(mask).count("1") == 2 and mask < 1 << j))


def test():
    cases = [(11, 5, 2), (43691, 17, 4)]
    cells = 0
    for p, r, u in cases:
        assert isprime(p) and isprime(r) and p % 8 == 3
        assert pow(-2, r, p) == 1 and (-2) % p != 1
        assert u*u % r == r-1 and f(u,p) == 1
        for k in range(1, 11):
            for j in range(k+1):
                xs = [u]*j + [r-1]*(k-j)
                out = signs(xs,r,p)
                assert all(v == expected(mask,j) for mask,v in enumerate(out))
                assert sum(out)%2 == f(prod(xs)%r,p)
                cells += len(out)
    examples = [
        (11,5,2,(3,13,17),(1,1,1),0,5,439569),
        (43691,17,4,(53,151,13,149),(1,1,1,1),2,3,240306144279721),
        (43691,17,4,(53,83,149,47),(1,1,3,1),2,5,467758028418178125882409),
        (43691,17,4,(13,47,149,157,191),(1,1,1,1,1),0,4,7452826251962439049),
    ]
    x = symbols('X')
    norm_count = direct_count = 0
    for p,r,u,qs,aa,j,e,n in examples:
        assert len(qs)==len(set(qs)) and all(isprime(q) and q not in (p,r) for q in qs)
        assert n == prod(q**(2*a) for q,a in zip(qs,aa))
        k=n.bit_length()-1
        assert 6*2**k <= 4*n < 7*2**k and 2*p**e <= n < 3*p**e
        xs=[pow(q,2*a,r) for q,a in zip(qs,aa)]
        assert xs == [u]*j+[r-1]*(len(qs)-j)
        # Independent exponent-level Mobius product, with every R_d a p-unit.
        acc=[0]*(1<<len(qs))
        for powers in product(*(range(2*a+1) for a in aa)):
            support=[i for i,b in enumerate(powers) if b]
            if not support:
                continue
            mask=sum(1<<i for i in support)
            d=prod(q**b for q,b in zip(qs,powers))
            v=1
            for sub in range(1<<len(support)):
                m=d//prod(qs[i] for h,i in enumerate(support) if sub>>h&1)
                w=(pow(-2,m,p)-1)%p
                assert w
                v=v*(pow(w,-1,p) if bin(sub).count("1")%2 else w)%p
            acc[mask]^=bit(v,p)
            norm_count+=1
            if d<=1200:
                # Independent polynomial resultant of the actual leading H_2.
                phi=Poly(cyclotomic_poly(d,x),x,modulus=p)
                h=Poly(x+x*x*pow(2,-1,p),x,modulus=p)
                assert bit(int(phi.resultant(h)),p)==bit(v,p)
                direct_count+=1
        assert acc==signs(xs,r,p)
        assert sum(acc)%2==1
        print(n, 'negative blocks', [i for i,v in enumerate(acc) if v])
    print('PASS',cells,'Boolean cells;',norm_count,'factor signs;',direct_count,'independent modular resultants')


if __name__ == '__main__':
    test()
