"""Exact extension of #125; standard library only. Python 3.9+."""
from fractions import Fraction
from functools import lru_cache
from math import comb,gcd,isqrt,prod

def hfloor(n,p):
 h=0
 while n>=p: n//=p;h+=1
 return h

def ps(B,j):
 S=[]
 for k in range(j+1):
  S.append((B**(k+1)-sum(comb(k+1,i)*S[i] for i in range(k)))//(k+1))
 return S[j]

class Harmonic:
 def __init__(self,p):self.p=p
 @lru_cache(None)
 def pref(self,K,j):
  p=self.p; M=p**K;a=[0]
  for r in range(1,p):a.append((a[-1]+pow(pow(r,-1,M),j+1,M))%M)
  return a
 def units(self,n,K):
  p=self.p; B,r=divmod(n,p)
  return sum((-p)**j*(ps(B,j)*self.pref(K,j)[-1]+B**j*self.pref(K,j)[r]) for j in range(K))%p**K
 def scaled(self,n,K):
  p=self.p;h=hfloor(n,p)
  return sum(p**(h-j)*self.units(n//p**j,K-h+j) for j in range(h+1) if K-h+j>0)%p**K
 def hmod(self,n,k):
  h=hfloor(n,self.p);v=self.scaled(n,h+k);assert v%self.p**h==0;return v//self.p**h
 def tree(self):
  p=self.p;pref=self.pref(1,0);nodes=[n for n in range(1,p) if pref[n]==0];out=[];levels=0
  while nodes:
   new=[]
   for n in nodes:
    z=self.hmod(n,2);assert z%p==0;out.append((n,z));target=-(z//p)%p
    new.extend(n*p+r for r,t in enumerate(pref) if t==target)
   nodes=new;levels+=1
   if levels>50 or len(out)>50000:raise ValueError('limit')
  return out,levels

BIG=486300457796473897606592192268643805003169134408143
TOP=468004647451667045281287151037120677703594097905225583264717682562992621
FACTORS={103:(659,1637,140296767067462385248181758419325329763),107:(114713,3110651,5006069,45658337414758411992375293261),167:(TOP,)}
CERTS={
366533551:(6,{2:1,3:2,5:2,67:1,12157:1}),12644220593:(3,{2:4,3271:1,241597:1}),281864588079748181323:(3,{2:1,3:1,17:1,29:1,139:1,54217:1,12644220593:1}),6198769702201342325166664078381:(2,{2:2,3:1,5:1,366533551:1,281864588079748181323:1}),140296767067462385248181758419325329763:(2,{2:1,3:2,7:2,67:1,383:1,6198769702201342325166664078381:1}),
4949143:(6,{2:1,3:1,11:2,17:1,401:1}),19796573:(2,{2:2,4949143:1}),86867441510293:(2,{2:2,3:2,121889:1,19796573:1}),26944384561449367965569:(6,{2:7,7:1,11:2,2861:1,86867441510293:1}),45658337414758411992375293261:(2,{2:2,5:1,193:1,439:1,26944384561449367965569:1}),3110651:(2,{2:1,5:2,62213:1}),5006069:(2,{2:2,71:1,17627:1}),
1012691:(2,{2:1,5:1,7:1,17:1,23:1,37:1}),38885237:(2,{2:2,13:1,491:1,1523:1}),121679339:(2,{2:1,11:1,23:1,240473:1}),3650380171:(3,{2:1,3:1,5:1,121679339:1}),2990783:(5,{2:1,23:1,79:1,823:1}),149539151:(11,{2:1,5:2,2990783:1}),22478736871328581:(2,{2:2,3:2,5:1,29:1,181:1,36497:1,651877:1}),3867265044442346543678431:(12,{2:1,3:3,5:1,7:1,227:1,401:1,22478736871328581:1}),246359008392539338271108677208386507:(13,{2:1,3:1,71:1,149539151:1,3867265044442346543678431:1}),TOP:(11,{2:2,3:1,5:1,407317:1,1012691:1,38885237:1,BIG:1})}
PLUS={2:4,33797:1,3650380171:1,246359008392539338271108677208386507:1}

def U(k,n):
 # Fibonacci U_k(1,-1), binary matrix power.
 def mul(a,b):return tuple(sum(a[i*2+t]*b[2*t+j] for t in range(2))%n for i in range(2) for j in range(2))
 a=(1,0,0,1);b=(1,1,1,0)
 while k:
  if k&1:a=mul(a,b)
  b=mul(b,b);k//=2
 return a[2]

@lru_cache(None)
def prime(n):
 assert n>=2
 if n<10**6:assert all(n%d for d in range(2,isqrt(n)+1));return True
 if n==BIG:
  assert gcd(n,10)==1 and prod(q**e for q,e in PLUS.items())==n+1
  assert all(q<n and e>0 and prime(q) for q,e in PLUS.items())
  assert U(n+1,n)==0 and all(gcd(U((n+1)//q,n),n)==1 for q in PLUS)
  return True
 a,fs=CERTS[n];assert prod(q**e for q,e in fs.items())==n-1
 assert all(q<n and e>0 and prime(q) for q,e in fs.items())
 assert pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in fs)
 return True

def val(n,p):
 e=0
 while n%p==0:n//=p;e+=1
 return e

def main():
 for p,count,levels,w,Q,u in [(103,63,13,61,3721,7),(107,3,2,71,5041,31),(167,526,48,23,12167,20)]:
  assert prime(p) and p%4==3
  H=Harmonic(p);out,k=H.tree();assert (len(out),k)==(count,levels)
  assert not [(n,z) for n,z in out if n%4==3 and n%p and z in (0,p*p-p)]
  for n in range(1,3*p+1):
   h=hfloor(n,p);M=p**(h+3)
   direct=sum(p**(h-val(i,p))*pow(i//p**val(i,p),-1,M) for i in range(1,n+1))%M
   assert H.scaled(n,h+3)==direct
  H.pref.cache_clear()
  f=sum((Fraction(1,i) for i in range(1,p+1)),Fraction());fs=FACTORS[p]
  assert prod(fs)==f.numerator and all(prime(q) for q in fs)
  eligible=[q for q in fs if q!=p and q%4==3 and pow(q,(p-1)//2,p)==p-1]
  assert all((f.numerator+q*f.denominator)%(q*q) for q in eligible)
  n=p*p;assert prime(w) and w>3 and n%w and Q==w**hfloor(n,w) and 2*Q<=n<3*Q
  assert u==n*(pow(2,n,w)+1)*pow(3,-1,w)%w and pow(u,(w-1)//2,w)==w-1
  print(p,count,levels,'reverse eligible',eligible,'square',w,Q,u)
 print('prime certificates',prime.cache_info())
if __name__=='__main__':main()
