"""Screen q=113 upper odd support via the exact relative norm, not a large integer W."""
from argparse import ArgumentParser
from math import isqrt
from pathlib import Path
from time import monotonic
from flint import fmpz,nmod_poly
from sympy import isprime,primitive_root

def residue_classes(q):
 n=q*q
 assert q==113
 r=pow(int(primitive_root(n)),q*(q-1)//7,n)
 return sorted({pow(r,k,n) for k in range(7)})
def prime_table(b):
 a=bytearray(b"\1")*(b+1);a[:2]=b"\0\0"
 for h in range(2,isqrt(b)+1):
  if a[h]:a[h*h:b+1:h]=b"\0"*((b-h*h)//h+1)
 return [i for i in range(2,b+1) if a[i]]
def sieve(first,stride,cap,small):
 if first>cap:return []
 kmax=(cap-first)//stride
 a=bytearray(b"\1")*(kmax+1)
 for p in small:
  if stride%p==0:continue
  j=-first*pow(stride,-1,p)%p
  if j<=kmax:a[j:kmax+1:p]=b"\0"*((kmax-j)//p+1)
  if p>=first and (p-first)%stride==0:a[(p-first)//stride]=1
 return [first+k*stride for k,v in enumerate(a) if v]
def progression(q,r,cap,small):
 n=q*q
 start=r if r%2 else r+n
 out=[p for p in sieve(start,2*n,cap,small) if p>n]
 bound=min(cap,1000000)
 assert [p for p in out if p<=bound]==[
    p for p in range(start,bound+1,2*n) if p>n and isprime(p)]
 return out
def tree(primes):
 t=[[fmpz(p) for p in primes]]
 while len(t[-1])>1:
  a=t[-1]
  t.append([a[i]*a[i+1] if i+1<len(a) else a[i] for i in range(0,len(a),2)])
 return t
def remainders(v,T):
 a=[v%T[-1][0]]
 for lev in reversed(T[:-1]):a=[a[j//2]%m for j,m in enumerate(lev)]
 return a
def main(cap,row):
 q=113;n=q*q
 D=[fmpz(int(s,16)) for s in row.read_text().splitlines()]
 assert len(D)<=q-1
 t=monotonic()
 small=prime_table(isqrt(cap))
 allhits=[]
 sizes=[]
 for r in residue_classes(q):
  P=progression(q,r,cap,small)
  sizes.append(len(P))
  hits=[]
  for i in range(0,len(P),256):
   block=P[i:i+256]
   T=tree(block)
   v=[remainders(d,T) for d in D]
   for p,x in zip(block,zip(*v)):
    if p==block[0] or p==block[-1]:
     assert all(int(c)==d%p for c,d in zip(x,D))
    f=nmod_poly([int(c) for c in x],p)
    g=nmod_poly([1]*q,p).gcd(f)
    if g.degree():
     hits.append((p,g.degree()))
     print("hit",r,p,g.degree(),flush=True)
  print("progression",r,len(P),hits,round(monotonic()-t,3),flush=True)
  allhits+=hits
 print("done",cap,allhits,round(monotonic()-t,3),flush=True)
 if cap==10**9: assert sizes==[4011,4012,4085,4025,4045,4026,4037] and not allhits
if __name__=="__main__":
 a=ArgumentParser()
 a.add_argument("--cap",type=int,default=10**9)
 a.add_argument("--row",required=True,type=Path)
 p=a.parse_args();main(p.cap,p.row)
