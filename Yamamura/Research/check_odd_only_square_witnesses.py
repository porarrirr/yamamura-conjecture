"""Independent large-degree witness checks, without factor caches."""
from sympy import Poly, symbols
x=symbols('x')
for s,p in [(31476181,139),(31208129,149),(31413031,181),(33512879,149),(33455311,151),(33994759,163),(33319705,173)]:
 n=s*s;q=1;d=n
 while q*p<=n:q*=p
 while d%p==0:d//=p
 m=n//q
 H=Poly(sum(pow(j,-1,p)*x**j for j in range(1,m+1))+int(q==1),x,modulus=p)
 assert d==n or H.eval(1)%p
 J=H*Poly(x-1,x,modulus=p);u=Poly(1,x,modulus=p);v=Poly(x,x,modulus=p).rem(J);k=d
 while k:
  if k&1:u=(u*v).rem(J)
  v=(v*v).rem(J);k//=2
 B=(u-Poly(1,x,modulus=p)).exquo(Poly(x-1,x,modulus=p));assert not B.is_zero
 r=int(H.resultant(B))*pow(int(H.LC())%p,d-1-B.degree(),p)%p
 assert pow(r,(p-1)//2,p)==p-1
 print(s,n,p,m,r)
