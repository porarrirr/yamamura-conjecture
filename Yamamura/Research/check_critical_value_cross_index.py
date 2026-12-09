import math
import sys
import sympy as sp

x,t=sp.symbols('x t')

def check(n):
    q=math.isqrt(n)
    assert q*q==n and sp.isprime(q) and q%2==1
    k=n.bit_length()-1
    assert 6*(1<<k)<=4*n<7*(1<<k)
    L=math.lcm(*range(1,n+1))
    A=sp.Poly(L+sum((L//j)*x**j for j in range(1,n+1)),x)
    Q1=sp.Poly(sp.cyclotomic_poly(q,x),x)
    Q2=sp.Poly(sp.cyclotomic_poly(n,x),x)
    C1=sp.resultant(Q1.as_expr(),t-A.rem(Q1).as_expr(),x)
    C2=sp.resultant(Q2.as_expr(),t-A.rem(Q2).as_expr(),x)
    R1=int(C1.subs(t,0)); R2=int(C2.subs(t,0))
    D=abs(int(sp.resultant(Q1.as_expr(),Q2.as_expr(),x)))
    V=abs(int(sp.resultant(C1,C2,t)))
    J,r=divmod(V,D)
    assert D==q**(q-1) and r==0 and J%2==1
    assert R1>0 and R2>0 and math.gcd(R1,R2)>0
    assert V%math.gcd(R1,R2)==0
    assert math.gcd(R1,n*J)==1
    assert math.isqrt(R1)**2!=R1
    print(f'n={n} R1 bits={R1.bit_length()} J bits={J.bit_length()} gcd(R1,nJ)=1: nonsquare certificate')

if __name__=='__main__':
    print(f'Python {sys.version.split()[0]}, SymPy {sp.__version__}')
    for n in (25,49): check(n)
