from argparse import ArgumentParser
from math import isqrt
from hashlib import sha256
from sympy import isprime
from pathlib import Path
from runpy import run_path
from time import monotonic

from flint import fmpz,nmod_poly

def run(row,helper,cap,cut,sign):
 assert sha256(helper.read_bytes()).hexdigest()==(
     "5d2d72289ab45f9607cf98d734118a7779ff4305d2dda3a44e884457aa6002c4")
 assert sha256(row.read_bytes()).hexdigest()==(
     "c2ac59a2bde130f3df61c312a4e45080a118ea96840d6807a43bfb10d48f6f4e")
 B=run_path(str(helper))
 q=113;n=q*q
 D=[fmpz(int(s,16)) for s in row.read_text().splitlines()]
 p0=12781
 wanted=p0-1 if sign=="negative" else 1
 t=monotonic()
 U=int(nmod_poly([1]*q,p0).resultant(nmod_poly([int(a%p0) for a in D],p0)))
 assert U==8534 and pow(U,(p0-1)//2,p0)==p0-1
 P=B["progression"](q,1,cap,B["prime_table"](isqrt(cap)))
 P=[p for p in P if p>cut and pow(p,(p0-1)//2,p0)==wanted]
 start=2*n+1+max(0,(cut-(2*n+1))//(2*n)+1)*(2*n)
 assert P==[p for p in range(start,cap+1,2*n)
            if pow(p,(p0-1)//2,p0)==wanted and isprime(p)]
 hits=[]
 for i in range(0,len(P),256):
  C=P[i:i+256];T=B["tree"](C)
  v=[B["remainders"](a,T) for a in D]
  for p,w in zip(C,zip(*v)):
   G=nmod_poly([1]*q,p).gcd(nmod_poly([int(x) for x in w],p))
   if G.degree():
    print("tail contact",p,G,monotonic()-t,flush=True)
    hits.append((p,G.degree()))
  if i%(10*256)==0:print("progress",i,len(P),C[-1],round(monotonic()-t,2),flush=True)
 print("upper split tail",sign,cut,cap,len(P),hits,round(monotonic()-t,3),flush=True)
 if cut==10**9 and cap==5*10**10:
  assert len(P)==(81863 if sign=="negative" else 81671) and not hits

if __name__=="__main__":
 p=ArgumentParser()
 p.add_argument("--row",type=Path,required=True)
 p.add_argument("--helper",type=Path,required=True)
 p.add_argument("--cap",type=int,default=50000000000)
 p.add_argument("--cut",type=int,default=1000000000)
 p.add_argument("--sign",choices=("negative","positive"),default="negative")
 a=p.parse_args()
 run(a.row,a.helper,a.cap,a.cut,a.sign)
