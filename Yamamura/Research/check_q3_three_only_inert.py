"""Two exact actual 3-only inert Q3 controls, without constructing F_n."""
from flint import nmod_poly, fmpz_mod_poly_ctx
from sympy import isprime
p=701
p2=p*p
m=28
d=189
X=nmod_poly([0,1],p)
H=nmod_poly([pow(j,-1,p) for j in range(1,m+1)],p)
S=nmod_poly([550,237,1],p)
C=fmpz_mod_poly_ctx(p2)
S2=C([550,237,1])
z=pow(C([0,1]),p*p,S2)
assert pow(z,d,S2)==1 and all(pow(z,d//q,S2)!=1 for q in (3,7))
assert S.factor()[1]==[(S,1)]

def inv(a,f):
 g,b,_=a.xgcd(f);assert g==1
 return b%f

def com(n):
 monic=H*pow(int(H.leading_coefficient()),-1,p)
 H0,rem=divmod(monic,S);assert rem==0 and H0.gcd(S)==1
 V=pow(X,n,H0*(X-1))-1
 D,rem=divmod(V,X-1);assert rem==0
 Q0=D*inv(S,H0)%H0
 Q1=(n%p)*inv((X*(X-1)*S.derivative())%S,S)
 return int(H0.resultant(Q0))*int(S.resultant(Q1))%p

def sparse(e,r):
 # Independently sum all terms in the two top layers, with at most 20k terms.
 w=pow(z,pow(p,e-1,d),S2)
 wsmall=[pow(w,i,S2) for i in range(d)]
 cof=[0]*d
 for k in range(1,m*p+r+1):
  c=pow(k//p,-1,p2) if k%p==0 else p*pow(k,-1,p)
  cof[k%d]+=c
 return sum((c*t for c,t in zip(cof,wsmall)),C([]))%S2

def check(a,b,e,r,vv,c0,norm0,u0,sg):
 n=3**(2*a)*7**(2*b); M=1<<(n.bit_length()-1)
 assert 6*M<4*n<7*M and n%p and n//p**e==m
 assert n//p**(e-1)==m*p+r
 S0=(pow(X,n,H)-1).gcd(H)
 if S0(1)==0:S0=S0//(X-1)
 assert S0==S
 # p fixes the order-seven coordinate and inverts the order-27 coordinate.
 u=pow(z,7*pow(7,-1,27),S2)
 v=pow(z,27*pow(27,-1,7),S2)
 assert z==u*v%S2 and pow(u,p,S2)==pow(u,26,S2)
 assert pow(v,p,S2)==v
 val=list(map(int,sparse(e,r).coeffs()))
 assert all(t%p==0 for t in val) and any(val) and [t//p for t in val]==vv
 norm=int(S.resultant(nmod_poly(vv,p)))%p
 c=com(n)
 assert c==c0 and norm==norm0 and c*norm%p==u0
 assert pow(u0,(p-1)//2,p)==sg
 print("actual 3-only Q3 orbit",a,b,e,r,c,norm,u0,sg)


if __name__=="__main__":
 assert isprime(p) and p%63==8 and p%27==26 and p%7==1
 check(3,181,108,159,[246,265],300,292,676,1)
 check(23,99,66,570,[464,523],567,411,305,700)
