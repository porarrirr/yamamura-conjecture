from math import isqrt
from sympy import Poly, symbols, factorint

p = 11
X = symbols('X')

def mul(a, b, g, mod):
    d = len(g)-1
    c = [0]*(2*d-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] = (c[i+j]+u*v) % mod
    for i in range(2*d-2, d-1, -1):
        for j in range(d):
            c[i-d+j] = (c[i-d+j]-c[i]*g[j]) % mod
    return c[:d]


def power(a, k, g, mod):
    out = [1]+[0]*(len(g)-2)
    while k:
        if k & 1:
            out = mul(out, a, g, mod)
        a = mul(a, a, g, mod)
        k //= 2
    return out


def prefix(m, b, g, z, mod):
    d = len(g)-1
    out = [0]*d
    w = [1]+[0]*(d-1)
    for j in range(1, p*m+b+1):
        w = mul(w, z, g, mod)
        c = pow(j//p, -1, mod) if j % p == 0 else p*pow(j, -1, mod)
        out = [(u+c*v)%mod for u,v in zip(out,w)]
    return out


for m, g, T, D, s, e in [
    (6,[6,3,2,-4,-1,1],80525,16105,14703865,13),
    (8,[-3,4,-1,2,-5,5,-2,1],9743585,9743585,22186143045,19),
]:
    d = len(g)-1
    polynomial = Poly(sum(c*X**i for i,c in enumerate(g)), X, modulus=p)
    harmonic = Poly(sum(m*pow(i,-1,p)*X**(i-1) for i in range(1,m+1)),X,modulus=p)
    assert polynomial == harmonic and polynomial.is_irreducible
    assert sum(pow(i,-1,p) for i in range(1,m+1))%p != 0
    x = [0,1]+[0]*(d-2)
    one = [1]+[0]*(d-1)
    assert power(x,T,g,p)==one
    assert all(power(x,T//q,g,p)!=one for q in factorint(T))
    assert D == __import__('math').prod(q**((a+1)//2) for q,a in factorint(T).items())
    z=power(x,p**d,g,p*p)
    assert power(z,T,g,p*p)==one
    for b in range(p):
        v=prefix(m,b,g,z,p*p)
        assert all(c%p==0 for c in v) and any(v)
    n=s*s; Q=1<<(n.bit_length()-1)
    assert 6*Q<=4*n<7*Q and m*p**e<=n<(m+1)*p**e
    assert s%p==0 and s%(p*p)!=0 and s%D==0
    assert (n//(p*p))%T==0 and e>=3
    b=n//(p**(e-1))-p*m
    print(f'm={m}, n={n}, e={e}, b={b}, first_digit={[c//p for c in prefix(m,b,g,z,p*p)]}, normalized valuation={2+d*p*p}')
print('PASS: two irreducibility/order checks, 22 first-digit checks, two ramified hard-square examples')
