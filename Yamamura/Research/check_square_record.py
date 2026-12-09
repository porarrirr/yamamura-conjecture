from sympy import Poly, symbols, primerange
x=symbols('x')
s=30367; n=s*s
for p in primerange(3,84):
    q=1; d=n
    while q*p<=n:q*=p
    while d%p==0:d//=p
    m=n//q
    H=Poly(sum(pow(j,-1,p)*x**(j-1) for j in range(1,m+1)),x,modulus=p)
    if H.degree()==0:
        r=pow(int(H.LC())%p,d-1,p); print(p,r,pow(r,(p-1)//2,p)); continue
    J=Poly(x-1,x,modulus=p)*H
    u=Poly(1,x,modulus=p); v=Poly(x,x,modulus=p).rem(J); k=d
    while k:
        if k&1:u=(u*v).rem(J)
        v=(v*v).rem(J); k//=2
    B=(u-Poly(1,x,modulus=p)).exquo(Poly(x-1,x,modulus=p))
    r=(int(H.resultant(B))*pow(int(H.LC())%p,d-1-B.degree(),p))%p if not B.is_zero else 0
    if d!=n and H.eval(1)%p==0:r=0
    print(p,r,pow(r,(p-1)//2,p))
