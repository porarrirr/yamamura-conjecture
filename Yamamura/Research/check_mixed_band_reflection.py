"""Exact finite-field certificate for partial reflection in square band m=9."""
from math import gcd, isqrt, lcm
from sympy import Poly, Symbol, factorint, isprime, Matrix

p,m,D=359,9,625247
x=Symbol('x')
P=Poly(sum((m*pow(j,-1,p)%p)*x**(j-1) for j in range(1,m+1)),x,modulus=p)
factors=[Poly(x+158,x,modulus=p),Poly(x**3-157*x**2-141*x-66,x,modulus=p),Poly(x**4+45*x**3+81*x**2-151*x-85,x,modulus=p)]
orders=[358,23134139,1845590240]
L=lcm(*orders)
M=L//gcd(L,D*D)
k=41242241

def power(a,e,f):
    r=Poly(1,x,modulus=p)
    while e:
        if e&1:r=(r*a)%f
        e//=2
        if e:a=(a*a)%f
    return r

def geom(n,f):
    if not n:return Poly(1,x,modulus=p),Poly(0,x,modulus=p)
    a,b=geom(n//2,f); c=(a*a)%f; d=(b+a*b)%f
    if n%2:return (c*Poly(x,x,modulus=p))%f,(d+c)%f
    return c,d

def norm(n):
    # determinant of multiplication by G_n on F_p[X]/P, no factorization used
    _,g=geom(n,P)
    cols=[(g*Poly(x**j,x,modulus=p))%P for j in range(m-1)]
    return int(Matrix([[int(c.nth(i)) for c in cols] for i in range(m-1)]).det())%p

def sign(u):
    r=pow(u%p,(p-1)//2,p)
    return -1 if r==p-1 else r

def hard_interval(e):
    a,b=m*p**e,(m+1)*p**e
    Q=1<<(a.bit_length()-1)
    return max(a,3*Q//2),min(b,7*Q//4)

def main():
    assert isprime(p) and p%4==3
    a=Poly(1,x,modulus=p)
    for f,d in zip(factors,orders):
        assert f.is_irreducible
        a*=f
        assert power(Poly(x,x,modulus=p),d,f).is_one
        for q in factorint(d):assert not power(Poly(x,x,modulus=p),d//q,f).is_one
    assert a==P and P.eval(1)%p!=0
    assert L==238525928207840 and D==7*179*499 and M==381490720
    assert k*k%37==36 and k%(M//37)==1 and gcd(k,M)==1
    for d,sgn in zip(orders,[1,-1,1]):assert (D*D*(k*k-sgn))%d==0
    checked=0
    for t in range(1,200,2):
        if t%37==0 or t%p==0 or k*t%p==0:continue
        n=(D*t)**2;nn=(D*k*t)**2
        A,B=norm(n),norm(nn)
        assert A and B and sign(A)==-sign(B)
        checked+=1
    print('paired quotient norm checks',checked)
    for e in (7,9,11,13):
        a,b=hard_interval(e)
        low=(isqrt(a-1)+D)//D;high=isqrt(b-1)//D
        for t in range(low|1,min(high,low+100000)+1,2):
            if t%37==0 or t%p==0:continue
            n=(D*t)**2; A=norm(n)
            if sign(A)==-1:
                assert a<=n<b
                print('hard witness',e,t,D*t,n,A);break
        # find a paired class representative within the same actual interval
        for t in range(low|1,min(high,low+100000)+1,2):
            if t%37==0 or t%p==0:continue
            tt=(k*t)%M;tt+=((low-tt+M-1)//M)*M
            if tt>high or tt==t or tt%p==0:continue
            n,nn=(D*t)**2,(D*tt)**2
            assert a<=n<b and a<=nn<b
            A,B=norm(n),norm(nn)
            assert A and B and sign(A)==-sign(B)
            print('same interval pair',e,t,tt,n,nn,A,B);return
    raise AssertionError('no same-interval pair')
if __name__=='__main__':main()
