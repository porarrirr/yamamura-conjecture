from math import comb,isqrt
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_factor,gf_irreducible_p,gf_mul,gf_pow,gf_pow_mod
P=[211,223,227,239,241,251,257,263,277,281,293,307,311,317,331,337,347,349,353,367,373,379,383,389]
COUNTS=[59,3,31,3,3,3,20,3,3,3,3,3,3,3,3,3,3,47,3,21,29,7,79,41,19]
BAD86=[1,173,201,177,182,241,235,173,193,247,183,89,242,158,105,135,36,235,251,154,43,208,200,168,251,30,91,256]

def tree(p,K=18):
 M=p**K
 f=[sum(pow(p*b+s,-1,M) for s in range(1,p))%M for b in range(K)]
 dif=[]
 while f:
  dif.append(f[0]);f=[(y-x)%M for x,y in zip(f,f[1:])]
 by={};hr=0
 for r in range(p):
  if r:hr=(hr+pow(r,-1,p))%p
  by.setdefault(hr,[]).append(r)
 nodes=[];level=[];hr=0
 for r in range(1,p):
  hr=(hr+pow(r,-1,M))%M
  if hr%p==0:level.append((r,hr))
 for depth in range(1,K-1):
  if not level:return nodes,depth
  nodes.extend(level)
  mod=p**(K-depth);nxt=[]
  for B,H in level:
   rs=by.get((-(H//p))%p,[])
   if not rs:continue
   full=sum(comb(B,j)*dif[j-1] for j in range(1,K-depth+1))%mod
   partial=0;last=0
   for r in rs:
    partial=(partial+sum(pow(p*B+s,-1,mod) for s in range(last+1,r+1)))%mod;last=r
    v=(H//p+full+partial)%mod
    assert v%p==0
    nxt.append((p*B+r,v))
  level=nxt
 raise AssertionError('precision exhausted without empty generation')

def bad_factors(p,b):
 g=[pow(i,-1,p) for i in range(b,0,-1)]
 lc,fac=gf_factor(g,p,ZZ);prod=[lc];bad=[]
 for f,e in fac:
  assert f[0]==1 and e>0 and gf_irreducible_p(f,p,ZZ)
  prod=gf_mul(prod,gf_pow(f,e,p,ZZ),p,ZZ)
  d=len(f)-1
  if d%2 and f!=[1,p-1]:
   u=p-1;u//=u&-u
   norm_bad=pow((-f[-1])%p,u,p)==1
   v=p**d-1;v//=v&-v
   assert norm_bad==(gf_pow_mod([1,0],v,f,p,ZZ)==[1])
   if norm_bad:bad.append(f)
 assert prod==g
 return bad

def main():
 total_nodes=total_safe=0
 for p,count in zip(P,COUNTS):
  assert p>2 and all(p%d for d in range(2,isqrt(p)+1))
  nodes,depth=tree(p);assert len(nodes)==count
  assert all((h+p)%(p*p) and h%(p*p) for m,h in nodes if m%2 and m%p)
  total_nodes+=len(nodes)
  limit=96 if p==257 else 16
  safe=[]
  for b in range(1,limit+1):
   bad=bad_factors(p,b)
   if not bad:safe.append(b)
   if p==257:assert bad==([BAD86] if b==86 else [])
  total_safe+=len(safe)
  print(p,count,depth,','.join(map(str,safe)),flush=True)
 assert total_safe==316
 print('complete trees',len(P),'nodes',total_nodes,'safe bands',total_safe,flush=True)
if __name__=='__main__':main()
