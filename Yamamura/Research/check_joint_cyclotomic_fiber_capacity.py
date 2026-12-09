from math import gcd, lcm
from itertools import combinations
import sympy as S

X, Y = S.symbols('X Y')

def defect(d, p):
    rad = int(S.prod(S.factorint(d)))
    b = int(S.n_order(p, rad))
    c = gcd(d, pow(p, b, d) - 1)
    J = d // c
    assert int(S.n_order(p, c)) == b
    assert int(S.n_order(p, d)) == b * J
    return b, c, J

def valuation(a, p):
    assert a
    k = 0
    while a % p == 0:
        a //= p
        k += 1
    return k

def lift_root(y, c, p, depth):
    mod = p
    for _ in range(1, depth):
        digit = (-(pow(y, c, mod*p)-1)//mod * pow(c*pow(y, c-1, p), -1, p)) % p
        y += digit*mod
        mod *= p
        assert pow(y, c, mod) == 1
    return y

def check_split_base(A, d, p):
    b, c, J = defect(d, p)
    assert b == 1 and J > 1
    R = int(S.resultant(S.cyclotomic_poly(d, X), A.as_expr(), X))
    V = valuation(R, p)
    mod = p**(V+1)
    depth, unit = 0, 1
    for y0 in range(1, p):
        if pow(y0, c, p) != 1 or S.n_order(y0, p) != c:
            continue
        y = lift_root(y0, c, p, V+1)
        blocks = [0]*J
        for (i,), a in A.terms():
            blocks[i % J] = (blocks[i % J] + int(a)*pow(y, i//J, mod)) % mod
        k = min(valuation(a, p) for a in blocks if a)
        depth += J*k
        B = sum((a//p**k % p)*X**r for r, a in enumerate(blocks))
        unit = unit * int(S.resultant(X**J-y0, B, X)) % p
    assert V == depth and (R//p**V) % p == unit
    return V

def actual(n):
    D = lcm(*range(1, n+1))
    return S.Poly(D+sum(D//i*X**i for i in range(1,n+1)), X)

# Full-fiber occupancy: a joint exclusion not obtained from the individual
# bounds of #76. No assertion that either candidate is actually singular.
n, p, L = 161**2, 25939, 23
assert S.isprime(p) and p > n
q = 1 << (n.bit_length()-1)
assert 6*q <= 4*n < 7*q
f = []
for d in (3703, n):
    assert n % d == 0
    b, c, J = defect(d,p)
    assert J == L and b == 33
    assert b*J*(J+1) <= n and (b*J)%2 == 1
    f.append(b*J)
assert sum(f)*(L+1) > n

# Exact integer norms and their p-free units for actual normalized F_n.
actual_checks = []
for n, d, p in [(9,9,7),(9,9,13),(25,25,11),(25,25,31),
                 (49,49,29),(49,49,43)]:
    actual_checks.append(check_split_base(actual(n), d, p))

# Nontrivial, unequal fiber depths in a synthetic polynomial, not F_n.
# Exactly one primitive fifth-root fiber has prescribed depth k.
for k in (1,2,3):
    p, d = 11, 25
    y = lift_root(3,5,p,k+1)
    A = S.Poly(X**5-y+p**k*X, X)
    assert check_split_base(A,d,p) == 5*k

# Check the exact integral resultant composition identity at nonsplit bases.
for d,p in [(9,5),(9,19),(25,3),(49,3),(27,7)]:
    b,c,J = defect(d,p)
    if J == 1:
        continue
    A = actual(d)
    T = S.resultant(X**J-Y,A.as_expr(),X)
    assert S.resultant(S.cyclotomic_poly(c,Y),T,Y) == S.resultant(S.cyclotomic_poly(d,X),A.as_expr(),X)
print('PASS: strict joint obstruction; six actual valuation/unit checks', actual_checks,
      '; three positive synthetic depth checks; exact norm composition')
