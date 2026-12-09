"""Exact actual norm congruence controls (not a universal proof)."""
import sympy as s
from math import lcm

x = s.symbols("x")
for q in [5, 7, 11, 13, 17, 19]:
    n = q*q
    m = q**6
    L = lcm(*range(1, n+1))
    a = [L % m] + [(L//j) % m for j in range(1, n+1)]

    def norm(d):
        rows = [0]*d
        for i,c in enumerate(a):
            rows[i%d] = (rows[i%d]+c)%m
        step = d//q
        for i in range(d-step, d):
            for j in range(q-1):
                k = i-(q-1)*step+j*step
                rows[k] = (rows[k]-rows[i])%m
        A = s.Poly.from_list(rows[:d-step][::-1], x)
        B = s.Poly(s.cyclotomic_poly(d, x), x)
        return int(B.resultant(A))%m

    U, V = norm(q), norm(q*q)
    H = sum(pow(j,-1,m) for j in range(1,q))%m
    assert H % (q*q) == 0
    got = V*pow(pow(U,q,m),-1,m)%m
    expected = (1-2*q**3*H)%m
    assert got == expected, (q,got,expected)
    print(q, got, expected)
print("PASS: 6 relative actual norm congruences")
