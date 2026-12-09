from math import gcd, isqrt, lcm
import sympy as S

def sf_mul(a,b): return a*b//gcd(a,b)**2

def span(basis):
    v={1}
    for k in basis:
        assert k not in v
        v |= {sf_mul(a,k) for a in v}
    return v

def check_span(v, points):
    M=lcm(*v); r=(len(v)-1).bit_length()
    assert len(v)==2**r
    assert __import__('functools').reduce(int.__mul__,v,1)==M**(2**(r-1))
    for a in points:
        coprime=[k for k in v if gcd(k,a)==1]
        total=sum(int(S.kronecker_symbol(k,a)) for k in v)
        assert total in (0,len(coprime))
        if all(S.kronecker_symbol(k,a)==1 for k in v): assert total==len(v)

x=S.symbols('x'); n=9; L=lcm(*range(1,n+1))
A=L+sum(L//i*x**i for i in range(1,n+1))
R=[int(S.resultant(S.cyclotomic_poly(d,x),A,x)) for d in (3,9)]
assert R==[3137311,1531*113564970051005791]
assert all(S.isprime(p) for p in (3137311,1531,113564970051005791))
v=span(R)
check_span(v,list(range(1,301))+[1531,3137311,113564970051005791,1531*3137311])
# Actual hard n=49: compare full original determinant with Band-2 residue character.
n=49; L=lcm(*range(1,n+1)); A=L+sum(L//i*x**i for i in range(1,n+1))
R=int(S.resultant(sum(x**i for i in range(n)),A,x))
for p in (19,23):
    assert S.legendre_symbol(R,p)==S.legendre_symbol((pow(2,n,p)+1)*pow(3,-1,p)%p,p)==-1
# Abstract sign-algebra stress tests only (not harmonic examples).
for b in ([17,41],[17*41,73*89],[17,41,73,89]):
    check_span(span(b),range(1,301))
# Degree-adaptive individual controls outside #399; deterministic trial division.
for s,p,a in [(80265,2147490089,302524336),(80267,2147597339,1541183036),(80269,2147704171,1791207078),(113513,4295067079,575698506),(113515,4295218429,3531254824)]:
    n=s*s; k=n.bit_length()-1
    assert s%2==1 and 3*2**(k-1)<=n<7*2**(k-2)
    assert 2*p<=n<3*p and p>2 and p%2 and all(p%d for d in range(3,isqrt(p)+1,2))
    assert (pow(2,n,p)+1)*pow(3,-1,p)%p==a
    assert pow(a,(p-1)//2,p)==p-1 and S.jacobi_symbol(a,p)==-1
print('PASS: actual n=9 character span, actual n=49 determinant, 3 abstract sign controls, 5 individual large-degree certificates')
