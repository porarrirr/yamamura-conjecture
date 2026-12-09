from math import gcd, lcm
import sympy as S

x = S.symbols('x')
n, q = 3249, 19
assert n == 57**2 == 9*q*q and S.isprime(q)
k = n.bit_length()-1
assert 3*2**k <= 2*n and 4*n < 7*2**k
assert q*q <= n < q**3 and n//(q*q) == 9
assert [d for d in S.divisors(n) if d>1 and d%q] == [3,9]
H = S.Poly(sum(pow(j,-1,q)*x**j for j in range(1,10)),x,modulus=q)
assert int(H.eval(1))%q == 13
mods = [int(S.Poly(S.cyclotomic_poly(d,x),x,modulus=q).resultant(H))%q for d in (3,9)]
assert mods == [15,3]
assert all(pow(a,(q-1)//2,q)==q-1 for a in mods)
h = S.Poly(sum(2520//j*x**j for j in range(1,10)),x)
assert int(h.eval(1)) == 7129
assert [int(S.Poly(S.cyclotomic_poly(d,x),x).resultant(h)) for d in (3,9)] == [3109591,98481394090065580021]
L = lcm(*range(1,n+1))
a = [0]*9
a[0] = L
for j in range(1,n+1):
    a[j%9] += L//j
A = S.Poly(sum(c*x**i for i,c in enumerate(a)),x)
R = [int(S.Poly(S.cyclotomic_poly(d,x),x).resultant(A)) for d in (3,9)]
assert all(r>0 for r in R)
assert [r.bit_length() for r in R] == [9290,27872]
assert [r%q for r in R] == mods
assert [r%8 for r in R] == [5,5]
assert gcd(*R) == gcd(R[0],L) == 1
print('PASS:', n, q, mods, [r.bit_length() for r in R], 'gcds=1')
print('SymPy',S.__version__)
