#!/usr/bin/env python3
"""Exact all-prime cross-support cuts over the unfactored order-three norm."""
from argparse import ArgumentParser
from itertools import product
from collections import Counter
from math import gcd as igcd
from platform import machine, system
from glob import glob
from ctypes import *
from pathlib import Path
import flint
from time import monotonic
from math import lcm
from sympy import cyclotomic_poly, Symbol
from hashlib import sha256

assert system()=='Linux' and machine()=='x86_64' and flint.__version__=='0.9.0' and flint.__FLINT_VERSION__=='3.6.0'
lib=CDLL(glob(str(Path(flint.__file__).parent.parent/'python_flint.libs/libflint-*.so*'))[0])
Ptr=c_void_p
Buf=c_long*128
def bind(name, sig, ret):
 f=getattr(lib,name)
 f.argtypes=sig
 f.restype=ret
 return f
xx=bind('fmpz_set_str',[Ptr,c_char_p,c_int],c_int)
gg=bind('fmpz_get_str',[Ptr,c_int,Ptr],Ptr)
ff=bind('flint_free',[Ptr],None)
cl=bind('fmpz_clear',[Ptr],None)
ci=bind('gr_ctx_init_fmpz_mod',[Ptr,Ptr],None)
cc=bind('gr_ctx_clear',[Ptr],None)
pi=bind('gr_poly_init',[Ptr,Ptr],None)
pc=bind('gr_poly_clear',[Ptr,Ptr],None)
coeff=bind('gr_poly_set_coeff_fmpz',[Ptr,c_long,Ptr,Ptr],c_int)
getter=bind('gr_poly_get_coeff_scalar',[Ptr,Ptr,c_long,Ptr],c_int)
pn=bind('gr_poly_length',[Ptr,Ptr],c_long)
put=bind('gr_poly_one',[Ptr,Ptr],c_int)
equal=bind('gr_poly_equal',[Ptr,Ptr,Ptr],c_int)
add=bind('gr_poly_add',[Ptr,Ptr,Ptr,Ptr],c_int)
sub=bind('gr_poly_sub',[Ptr,Ptr,Ptr,Ptr],c_int)
mul=bind('gr_poly_mul',[Ptr,Ptr,Ptr,Ptr],c_int)
rem=bind('gr_poly_rem',[Ptr,Ptr,Ptr,Ptr],c_int)
scalar=bind('gr_poly_mul_fmpz',[Ptr,Ptr,Ptr,Ptr],c_int)
gcd=bind('gr_poly_xgcd_hgcd',[Ptr,Ptr,Ptr,Ptr,Ptr,c_long,c_long,Ptr],c_int)
def zset(k,z):assert xx(k,format(z,'x').encode(),16)==0
def zget(k):
 h=gg(None,16,k)
 try: return int(string_at(h),16)
 finally: ff(h)
class Ring:
 def __init__(self,M):
  self.M=M; self.ctx=Buf(); t=c_long(); zset(byref(t),M); ci(self.ctx,byref(t)); cl(byref(t))
 def __del__(self):cc(self.ctx)
 def poly(self,c=()):
  p=Poly(self)
  t=c_long()
  for i,a in enumerate(c):
   if a:
    zset(byref(t),int(a)); assert coeff(p.v,i,byref(t),self.ctx)==0
  cl(byref(t))
  return p
 def xgcd(self,f,g):
  h,s,t=Poly(self),Poly(self),Poly(self)
  c=gcd(h.v,s.v,t.v,f.v,g.v,24,36,self.ctx)
  return (c,h,s,t)
class Poly:
 def __init__(self,r):
  self.r=r;self.v=Buf();pi(self.v,r.ctx)
 def __del__(self):pc(self.v,self.r.ctx)
 def __len__(self):return pn(self.v,self.r.ctx)
 def __getitem__(self,i):
  t=c_long()
  try:
   assert getter(byref(t),self.v,i,self.r.ctx)==0
   return zget(byref(t))
  finally: cl(byref(t))
 def coefficients(self):return [self[i] for i in range(len(self))]
 def op(self,f,g):
  z=Poly(self.r)
  assert f(z.v,self.v,g.v,self.r.ctx)==0
  return z
 def __add__(self,g):return self.op(add,g)
 def __sub__(self,g):return self.op(sub,g)
 def __mul__(self,g):
  if isinstance(g,Poly): return self.op(mul,g)
  n=c_long(); zset(byref(n),int(g)); p=Poly(self.r)
  try: assert scalar(p.v,self.v,byref(n),self.r.ctx)==0
  finally:cl(byref(n))
  return p
 def __mod__(self,g):return self.op(rem,g)
 def __eq__(self,g):return equal(self.v,g.v,self.r.ctx)==0

start=monotonic()
def msg(*v):print(round(monotonic()-start,3),*v,flush=True)
def real_trace_polynomial(f):
 from flint import fmpz_poly as P
 assert f==f[::-1] and len(f)%2
 h=(len(f)-1)//2
 T=P([0,1])
 out=P([f[h]])
 previous,current=P([2]),T
 for j in range(1,h+1):
  if f[h+j]:out+=current*f[h+j]
  previous,current=current,T*current-previous
 assert out.degree()==h and out[h]==1
 return out


class RealPairs:
 def __init__(self,F):
  r=F.r
  self.R=r
  self.Psi=r.poly(real_trace_polynomial(F.coefficients()).coeffs())
  self.T=r.poly([0,1])
  self.zero=r.poly()
  self.powers=[(self.zero,r.poly([1]))]
 def plus(self,A,B):return (A[0]+B[0],A[1]+B[1])
 def minus(self,A,B):return (A[0]-B[0],A[1]-B[1])
 def scale(self,A,k):return (A[0]*k,A[1]*k)
 def raw_times(self,A,B):
  u,v=A; a,b=B
  x=u*a;y=v*b
  return x-y,(u+v)*(a+b)-x-y+self.T*y
 def times(self,A,B):
  u,v=self.raw_times(A,B)
  return u%self.Psi,v%self.Psi
 def lift(self,G):
  if len(G)==0:return self.zero,self.zero
  a=G.coefficients()
  def decompose(l,h):
   if h-l==1:return self.R.poly([a[l]]),self.zero
   k=(h-l-1).bit_length()-1
   while len(self.powers)<=k:
    self.powers.append(self.raw_times(self.powers[-1],self.powers[-1]))
   m=l+(1<<k)
   return self.plus(decompose(l,m),self.raw_times(decompose(m,h),self.powers[k]))
  u,v=decompose(0,len(a))
  return u%self.Psi,v%self.Psi
 def norm(self,A):
  u,v=A
  return (u*u+self.T*(u*v)+v*v)%self.Psi
 def cubic(self,U,V,W,t,w):
  def cube(a):return self.times(self.times(a,a),a)
  return self.minus(self.plus(cube(U),self.plus(self.scale(cube(V),t),self.scale(cube(W),w))),
                    self.scale(self.times(U,self.times(V,W)),3*t))


def real_fold(F,G):
 C=RealPairs(F)
 return C.Psi,C.norm(C.lift(G))


def support_leaves(F,G,stats):
 r=F.r
 code,H,U,V=r.xgcd(F,G)
 if code==0 and len(H) and H[len(H)-1]==1:
  assert U*F+V*G==H
  assert len(F%H)==len(G%H)==0
  stats['fast-leaves']+=1
  return [(r.M,len(H)>1)]
 # On a nonunit, shared prime powers among the two children are
 # harmless: this algorithm classifies prime support, not valuation.
 A,B=F,G
 while len(B):
  z=B[len(B)-1]
  u=igcd(z,r.M)
  if u!=1:
   assert 1<u<r.M
   stats['split-nonunits']+=1
   a,b=F.coefficients(),G.coefficients()
   answer=[]
   for m in (u,r.M//u):
    child=Ring(m)
    answer+=support_leaves(child.poly(a),child.poly(b),stats)
   return answer
  B=B*pow(z,-1,r.M)
  A,B=B,A%B
 stats['guarded-leaves']+=1
 return [(r.M,len(A)>1)]


def sanity():
 from flint import fmpz_poly as P
 from random import Random
 from sympy import factorint
 rng=Random(53361)
 cases=[(15,[1,0,1],[2,1]),(135,[1,0,1],[2,1]),
        (225,[-1,0,1],[1,3]),(45,[1,1,1],[1,1,0,5])]
 for M in (15,27,45,63,121,143,225,315,625):
  for _ in range(12):
   f=[rng.randrange(-12,13) for _ in range(rng.randrange(1,10))]+[1]
   g=[rng.randrange(-12,13) for _ in range(rng.randrange(1,7))]+[1]
   cases.append((M,f,g))
 stats=Counter()
 for M,f,g in cases:
  r=Ring(M)
  x,y=r.poly(f),r.poly(g)
  got=support_leaves(x,y,stats)
  value=int(P(f).resultant(P(g)))
  bad={p for p in factorint(M) if any(m%p==0 and hit for m,hit in got)}
  good={p for p in factorint(M) if any(m%p==0 and not hit for m,hit in got)}
  assert bad=={p for p in factorint(M) if value%p==0} and not bad&good
  assert bad|good==set(factorint(M))
 assert stats['split-nonunits']>0
 msg('exact integer resultant controls',len(cases),dict(stats))
 real_count=0
 for M,d in product((15,27,45,143,625),(5,7,9,15,25,35,49)):
  r=Ring(M)
  pp=cyclo_coeffs(d)
  A=[rng.randrange(-100,101) for _ in range(len(pp)*2)]
  f,g=r.poly(pp),r.poly(A)
  a,b=real_fold(f,g)
  assert len(a)*2-1==len(f)
  def residue_support(leaves):
   return {p for p in factorint(M) if any(m%p==0 and yes for m,yes in leaves)}
  assert residue_support(support_leaves(a,b,stats))==residue_support(support_leaves(f,g,stats))
  direct=int(P(pp).resultant(P(A)))
  assert residue_support(support_leaves(a,b,stats))=={p for p in factorint(M) if direct%p==0}
  real_count+=1
 msg('independent degree-half resultant controls',real_count)
 for M,d in product((45,91,143),(5,9,15,25,49)):
  r=Ring(M)
  f=r.poly(cyclo_coeffs(d))
  C=RealPairs(f)
  A=[r.poly([rng.randrange(-70,71) for i in range(len(f)+3)])%f for k in range(3)]
  u,v,w=A;t=rng.randrange(M)
  def cube(a):return ((a*a)%f*a)%f
  old=(cube(u)+cube(v)*t+cube(w)*(t*t)-((u*v)%f*w)*(3*t))%f
  new=C.cubic(C.lift(u),C.lift(v),C.lift(w),t,t*t)
  assert C.norm(new)==C.norm(C.lift(old))
 msg('cubic operations in the degree-half real pair algebra',15)


n=53361
def anchor():
 global L,M,x,R
 L=lcm(*range(1,n+1))
 a=L+sum(L//j for j in range(3,n+1,3))
 b=sum(L//j for j in range(1,n+1,3))
 c=sum(L//j for j in range(2,n+1,3))
 a,b=a-c,b-c
 M=abs(a*a-a*b+b*b)
 for p in (3,7,11):
  while M%p==0:M//=p
 x=(-a*pow(b,-1,M))%M
 assert (x*x+x+1)%M==0 and (a+b*x)%M==0
 digest=sha256(M.to_bytes((M.bit_length()+7)//8,'big')).hexdigest()
 assert digest=='30662f810beab1831448eb14f99f48df0f12dd4e1f3a862b6a7ba01547bbbba4'
 msg('anchor modulus bits and digest',M.bit_length(),digest)
 R=Ring(M)
 msg('generic composite context ready')


def cyclo_coeffs(m):
 if m==5929:
  q=list(map(int,reversed(cyclotomic_poly(77,Symbol('x'),polys=True).all_coeffs())))
  a=[0]*(77*(len(q)-1)+1)
  a[::77]=q
  return a
 return list(map(int,reversed(cyclotomic_poly(m,Symbol('x'),polys=True).all_coeffs())))
def extract(Q,m):
 a=[[0]*m for _ in range(Q)]
 a[0][0]=L
 for j in range(1,n+1):
  a[j%Q][j%m]+=L//j
 return [R.poly(z) for z in a]
def products(d,real_first=False):
 m=d//9 if d%9==0 else d
 f=R.poly(cyclo_coeffs(m))
 msg('polynomial',d,len(f)-1)
 if d%9:
  g=extract(1,m)[0]%f
  if real_first:
   F,G=real_fold(f,g)
   return F,[G]
  return f,[g]
 A=[z%f for z in extract(9,m)]
 msg('folded',d)
 def times(a,b):return (a*b)%f
 def cube(a):return times(times(a,a),a)
 O=[]
 C=RealPairs(f) if real_first else None
 for t,w in ((x,x*x%M),(x*x%M,x)):
  U,V,W=[A[i]+A[i+3]*t+A[i+6]*w for i in range(3)]
  if C is not None:
   O.append(C.norm(C.cubic(C.lift(U),C.lift(V),C.lift(W),t,w)))
   msg('cubic in real pairs',d,len(O))
  else:
   O.append((cube(U)+cube(V)*t+cube(W)*w-times(U,times(V,W))*(3*t%M))%f)
   msg('cubic',d,len(O))
 return (C.Psi if C is not None else f),O
def bezout(f,g):
 msg('before bezout',len(f)-1,len(g)-1)
 stats=Counter()
 leaves=support_leaves(f,g,stats)
 assert not any(hit for m,hit in leaves),leaves
 msg('exact checked prime-support leaves',len(leaves),dict(stats))


if __name__=="__main__":
 parser=ArgumentParser(__doc__)
 parser.add_argument('--targets',nargs='*',default=[],type=int)
 parser.add_argument('--real',action='store_true',help='take the reciprocal real norm before solving Bezout')
 parser.add_argument('--real-first',action='store_true',help='perform the cubic operations in real pairs')
 parser.add_argument('--joint-orientations',action='store_true',help='verify one Bezout identity for the product of the orientation norms')
 args=parser.parse_args()
 sanity()
 if args.targets:anchor()
 for d in args.targets:
  assert d in (1089,1617,2541,4851,5929,7623,17787,53361)
  f,gs=products(d,args.real_first)
  if args.real and not args.real_first:
   rs=[real_fold(f,g) for g in gs]
   f=rs[0][0]
   assert all(h==f for h,g in rs)
   gs=[g for h,g in rs]
   msg('degree-half reciprocal norm',d,len(f)-1)
  if args.joint_orientations and len(gs)>1:
   a=gs[0]
   for b in gs[1:]:a=(a*b)%f
   gs=[a]
   msg('joint orientation unit test',d)
  for g in gs:bezout(f,g)
  msg('excluded all cross primes',3,d)
