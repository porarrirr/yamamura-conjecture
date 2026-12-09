from sympy import Poly, symbols
X=symbols('X')
for s,p in [(14720893,127),(15642081,149),(21352025,109),(29844871,149)]:
 n=s*s; q=1;d=n
 while q*p<=n:q*=p
 while d%p==0:d//=p
 m=n//q
 H=Poly(sum(pow(j,-1,p)*X**j for j in range(1,m+1))+int(q==1),X,modulus=p)
 assert d==n or H.eval(1)%p
 J=H*Poly(X-1,X,modulus=p)
 u=Poly(1,X,modulus=p);v=Poly(X,X,modulus=p).rem(J);k=d
 while k:
  if k&1:u=(u*v).rem(J)
  v=(v*v).rem(J);k//=2
 B=(u-Poly(1,X,modulus=p)).exquo(Poly(X-1,X,modulus=p))
 assert not B.is_zero
 r=int(H.resultant(B))*pow(int(H.LC())%p,d-1-B.degree(),p)%p
 assert pow(r,(p-1)//2,p)==p-1
 print(s,n,p,m,r)
