"""Exact p=29 odd-degree orbit certificates. Python 3.8+, SymPy 1.14."""
P=29
# Ascending monic coefficients; only odd-degree nonidentity odd-order factors.
F={4:[(4,2,11,1)],6:[(-1,-3,-8,1)],8:[(6,1)],9:[(9,1),(-1,2,-3,1)],16:[(5,10,-7,-13,-5,2,0,1,-14,1)],22:[(5,-11,8,1),(5,-11,-1,1)],23:[(4,8,-2,14,13,2,11,-1,-2,6,13,1)],26:[(6,1)]}
D={4:[6097],6:[871],8:[7],9:[7,871],16:[3626786493967],22:[6097,6097],23:[3050127441426457],26:[7]}
class Ring:
 def __init__(self,f,mod):
  self.f=f; self.mod=mod; self.d=len(f)-1
  self.one=(1,)+(0,)*(self.d-1); self.zero=(0,)*self.d
  self.x=(0,1)+(0,)*(self.d-2) if self.d>1 else (-f[0]%mod,)
 def add(self,a,b):return tuple((x+y)%self.mod for x,y in zip(a,b))
 def scale(self,a,c):return tuple(x*c%self.mod for x in a)
 def mul(self,a,b):
  d=self.d; t=[0]*(2*d-1)
  for i,x in enumerate(a):
   for j,y in enumerate(b):t[i+j]+=x*y
  for i in range(2*d-2,d-1,-1):
   c=t[i]%self.mod
   for j in range(d):t[i-d+j]-=c*self.f[j]
  return tuple(x%self.mod for x in t[:d])
 def power(self,a,n):
  b=self.one
  while n:
   if n&1:b=self.mul(a,b)
   a=self.mul(a,a);n//=2
  return b
 def val(self,a,h):
  for j in range(h):
   if any(x%P**(j+1) for x in a):return j
  return h
def table(m,f,d,h,e):
 assert e>=h-1
 R=Ring(f,P**h); alpha=R.power(R.x,P**((h-1)*R.d))
 assert R.power(alpha,d)==R.one
 S=[]
 for j in range(h):
  b=R.power(alpha,pow(P,-j,d)); lim=(m+1)*P**j-1
  a=R.one; sums=[R.zero]
  for i in range(1,lim+1):
   a=R.mul(a,b);sums.append(R.add(sums[-1],R.scale(a,pow(i,-1,R.mod))) if i%P else sums[-1])
  S.append(sums)
 vals=[]
 for k in range(P**(h-1)):
  v=R.scale(R.one,P**e if e<h else 0)
  for j in range(h):v=R.add(v,R.scale(S[j][m*P**j+k//P**(h-1-j)],P**j))
  vals.append(R.val(v,h))
 return vals
def direct(n,f,d,h):
 e=0
 while P**(e+1)<=n:e+=1
 R=Ring(f,P**h);a=R.power(R.x,P**((h-1)*R.d));z=R.power(a,pow(P,-e,d))
 t=R.one;v=R.scale(R.one,P**e)
 for k in range(1,n+1):
  t=R.mul(t,z);u=k;j=e
  while u%P==0:u//=P;j-=1
  if j<h:v=R.add(v,R.scale(t,P**j*pow(u,-1,R.mod)))
 return R.val(v,h)
def main():
 import sympy as sp
 x=sp.symbols('x')
 for m in range(1,P):
  H=sp.Poly(sum(pow(i,-1,P)*x**i for i in range(1,m+1)),x,modulus=P)
  c,fac=sp.factor_list(H);prod=sp.Poly(c,x,modulus=P);actual={}
  for g,k in fac:
   assert g.is_irreducible;prod*=g**k
   f=tuple(int(a) for a in reversed(g.all_coeffs()));b=g.degree()
   if b%2==0 or g.eval(0)==0:continue
   R=Ring(f,P);N=(P**b-1)//4
   if R.power(R.x,N)!=R.one or R.x==R.one:continue
   order=N
   for l,k in sp.factorint(N).items():
    assert sp.isprime(l)
    for _ in range(k):
     if R.power(R.x,order//l)==R.one:order//=l
     else:break
   actual[f]=order
  assert prod==H and actual==dict(zip(F.get(m,[]),D.get(m,[]))),(m,actual)
 print('28 full factor audits')
 expected={(8,0,2):[20],(9,0,1):[4,11],(26,0,2):[3,15]}
 count=0
 for m,fs in F.items():
  for idx,(f,d) in enumerate(zip(fs,D[m])):
   for e in (1,2):
    t=table(m,f,d,2,e)
    assert min(t)>=1 and [r for r,v in enumerate(t) if v==2]==expected.get((m,idx,e),[])
    count+=len(t)
 print('second digit cells',count)
 expected3={(8,2):[(20,27)],(8,3):[(20,25)],(26,2):[(3,5),(3,7),(3,19),(15,25)],(26,3):[(3,4),(3,23),(15,2),(15,6),(15,13)]}
 for m in (8,26):
  for e in (2,3):
   t=table(m,F[m][0],7,3,e)
   assert min(t)>=1
   assert [(r,s) for r in range(P) for s in range(P) if t[r*P+s]==3]==expected3[m,e]
   t2=table(m,F[m][0],7,2,2)
   assert all(min(v,2)==t2[k//P] for k,v in enumerate(t))
 print('3364 third digit cells')
 for n,m,idx in [(245,8,0),(273,9,0),(777,26,0),(8281,9,0),(103649,4,0)]:
  e=0
  while P**(e+1)<=n:e+=1
  h=min(e+1,3);k=n//P**(e-h+1)-m*P**(h-1)
  v=direct(n,F[m][idx],D[m][idx],h)
  assert v==table(m,F[m][idx],D[m][idx],h,e)[k]==1,(n,v)
 print('5 direct normalized harmonic sums')
if __name__=='__main__':main()
