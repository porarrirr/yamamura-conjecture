"""Exact finite certificates for the top cyclotomic seed bridge; Python + SymPy."""
from math import gcd, lcm, prod, isqrt
from sympy import Poly, cyclotomic_poly, divisors, jacobi_symbol, mobius, resultant, symbols

x = symbols('x')

def strip(a, b):
    while (g := gcd(a, b)) > 1:
        a //= g
    return a

def top_seed(n):
    a = b = 1
    for d in divisors(n):
        m = int(mobius(n // d))
        if m == 1:
            a *= 2**d + 1
        elif m == -1:
            b *= 2**d + 1
    assert a % b == 0
    return strip(a // b, n)

def evaluate(n, modulus, root=-2):
    assert modulus > 1
    coeff = [1] + [pow(k, -1, modulus) for k in range(1, n+1)]
    value, z = 1, 1
    layers = {d: 1 for d in divisors(n) if d > 1}
    for j in range(1, n):
        z = (root*z) % modulus
        v = 0
        for c in reversed(coeff):
            v = (v*z+c) % modulus
        value = value*v % modulus
        d = n//gcd(n, j)
        layers[d] = layers[d]*v % modulus
    assert value == prod(layers.values()) % modulus
    return value, layers

def prime(p):
    return p > 1 and all(p % k for k in range(2, isqrt(p)+1))

def independent_integer_layers(n, p):
    L = lcm(*range(1, n+1))
    A = Poly.from_list([L//k for k in range(n,0,-1)]+[L], x, modulus=p)
    return {d: int(resultant(Poly(cyclotomic_poly(d,x),x,modulus=p), A)) % p
            for d in divisors(n) if d>1}

for n, expected_gcd, expected_jacobi in [(25,1,1),(49,1,-1),(441,883,1),(841,1,-1)]:
    M=1<<(n.bit_length()-1)
    assert isqrt(n)**2==n and 6*M<=4*n<7*M
    B=top_seed(n)
    R, _ = evaluate(n,B)
    assert gcd(B,R)==expected_gcd
    B0=strip(B,R)
    assert jacobi_symbol(R,B0)==expected_jacobi
    print('top',n,B.bit_length(),gcd(B,R),int(jacobi_symbol(R,B0)))

for n,p,expected in [(25,251,[173,151]),(25,4051,[1776,3162]),
                      (441,3529,[437,3006,66,2008,2777,1441,1955,745])]:
    assert prime(p) and top_seed(n)%p==0 and top_seed(n)%(p*p)!=0
    assert pow(-2,n,p)==1 and all(pow(-2,d,p)!=1 for d in divisors(n) if d<n)
    actual=independent_integer_layers(n,p)
    assert list(actual.values())==expected
    R,layers=evaluate(n,p)
    L=lcm(*range(1,n+1))
    for d in actual:
        from sympy import totient
        assert layers[d]*pow(L,int(totient(d)),p)%p==actual[d]
    P=prod(actual.values())%p
    print('prime',n,p,'P',P,'Euler',pow(P,(p-1)//2,p))
    if p==3529:
        assert P==1727 and pow(P,(p-1)//2,p)==1
        assert all(pow(v,(p-1)//2,p)==1 for v in actual.values())

n,p=49,43
assert prime(p) and pow(-2,7,p)==1 and (-2)%p!=1
assert (2**n+1)//3%p==0 and (2**n+1)//3%(p*p)!=0
assert all((2**(s*s)+1)//3%p!=0 for s in [3,5])
actual=independent_integer_layers(n,p)
assert list(actual.values())==[35,1] and pow(35,(p-1)//2,p)==1
print('private lower',n,p,actual)

# Singular primitive prime: evaluate modulo p^2 using the Teichmuller lift of -2.
n,p=441,883
assert prime(p) and top_seed(n)%p==0 and top_seed(n)%(p*p)!=0
# -2 itself is generally not an n-th root modulo p^2; its p-th power is.
z0=pow(-2,p,p*p)
assert pow(z0,n,p*p)==1
coeff=[1]+[pow(k,-1,p*p) for k in range(1,n+1)]
R=1; z=1; hits=[]
for j in range(1,n):
    z=z*z0%(p*p);v=0
    for c in reversed(coeff):
        v=(v*z+c)%(p*p)
    if v%p==0:
        hits.append((j,n//gcd(n,j),v//p))
    R=R*v%(p*p)
assert len(hits)==1 and hits[0][1]==n and hits[0][2]!=0 and R%p==0 and R%(p*p)!=0
print('singular',n,p,hits,'R/p',R//p)

# Factorization-free composite-modulus lifting of the entire top seed.
n=441
B=top_seed(n)
modulus=B*B
z=-2
z=(z-(pow(z,n,modulus)-1)*pow(n*pow(z,n-1,modulus),-1,modulus))%modulus
assert z%B==(-2)%B and pow(z,n,modulus)==1
R,_=evaluate(n,modulus,z)
assert gcd(R,B)==gcd(R,modulus)==883
print('composite lift',n,'gcd',gcd(R,modulus))
