from itertools import product
from math import gcd, isqrt, lcm, prod
from random import Random
from sympy import Matrix, Poly, symbols, cyclotomic_poly, ZZ, divisors, resultant
from sympy.matrices.normalforms import smith_normal_form

X = symbols('x')

def fourth_root(x):
    q = isqrt(isqrt(x))
    assert q**4 == x
    return q

def alternating(blocks):
    # Sort p-primary lengths simultaneously, without factoring.
    a = [v for block in blocks for v in block]
    for i in range(len(a)):
        for j in range(i+1, len(a)):
            a[i], a[j] = gcd(a[i], a[j]), lcm(a[i], a[j])
    assert all(y % x == 0 for x, y in zip(a, a[1:]))
    assert prod(a) == prod(prod(b) for b in blocks)
    a.reverse()
    u, v = prod(a[::2]), prod(a[1::2])
    assert u % v == 0
    o = u//v
    assert a[0] % o == 0
    assert prod(a) == o*v*v
    return o, a[0], a

def energy(blocks):
    z = [[prod(gcd(x,y) for x in a for y in b) for b in blocks] for a in blocks]
    h = prod(prod(row) for row in z)
    t = lcm(*(prod(z[i][j] for i in range(len(z)) for j in range(len(z))
                   if bits[i] and not bits[j]) for bits in product((0,1),repeat=len(z))))
    assert h % t**4 == 0
    return h//t**4

def val(x,p):
    j = 0
    while x % p == 0:
        x //= p
        j += 1
    return j

def synthetic():
    rng = Random(397)
    for _ in range(300):
        blocks = [[prod(p**rng.randrange(4) for p in (2,3,5))
                   for _ in range(rng.randint(1,3))] for _ in range(rng.randint(1,4))]
        o,t,a = alternating(blocks)
        e = energy(blocks)
        assert e % o == 0
        fourth_root(e//o)
        for p in (2,3,5):
            heights = [val(x,p) for x in a]
            layer = [sum(h>=j for h in heights) for j in range(1,max(heights)+1)]
            assert val(o,p) == sum(b%2 for b in layer)
            assert all(sum((-1)**i for i,h in enumerate(heights) if h>=j)==b%2
                       for j,b in enumerate(layer,1))
    print('300 synthetic exact groups PASS')

def actual(n):
    L = lcm(*range(1,n+1))
    A = Poly(L+sum((L//j)*X**j for j in range(1,n+1)),X,domain=ZZ)
    blocks, norms = [], []
    for d in divisors(n)[1:]:
        f = Poly(cyclotomic_poly(d,X),X,domain=ZZ)
        rem = A.rem(f)
        cols = []
        for i in range(f.degree()):
            cols.append([int(rem.nth(k)) for k in range(f.degree())])
            rem = (rem*Poly(X,X,domain=ZZ)).rem(f)
        mat = Matrix(cols).T
        S = smith_normal_form(mat,domain=ZZ)
        a = [abs(int(S[i,i])) for i in range(S.rows)]
        R = abs(int(resultant(f,A)))
        assert prod(a) == R == abs(int(mat.det()))
        # Independently compute the exponent from the inverse of A mod Phi_d.
        inv = A.invert(f)
        assert lcm(*(int(c.q) for c in inv.all_coeffs())) == max(a)
        blocks.append(a)
        norms.append(R)
    o,t,_ = alternating(blocks)
    e = energy(blocks)
    assert e%o == 0
    q = fourth_root(e//o)
    assert t == lcm(*(max(b) for b in blocks))
    G = Poly(sum(X**i for i in range(n)), X, domain=ZZ)
    D = lcm(*(int(c.q) for c in A.invert(G).all_coeffs()))
    assert D % t == 0 and (n*t) % D == 0
    print(n, 'digits(P,O,E,T)=',tuple(len(str(x)) for x in (prod(norms),o,e,t)),
          'fourth root(E/O)=',q,'T/O=',t//o,'D/T=',D//t,'O nonsquare=',isqrt(o)**2 != o)

if __name__ == '__main__':
    synthetic()
    for n in (9,15,21,25):
        actual(n)
