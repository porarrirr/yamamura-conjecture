from math import lcm
from sympy import primerange, isprime, primitive_root
from pathlib import Path
from struct import unpack
from flint import fmpz_poly,nmod_poly
from check_q79_relative_base import Packet, folded, exact_norm_dual
from check_q79_composite_rows import CompositeCut, Nonunit

def get(f):
 r=f.read(4)
 if len(r)!=4:raise ValueError('truncation')
 k,=unpack('<I',r); b=f.read(k)
 if len(b)!=k:raise ValueError('truncation')
 return int.from_bytes(b,'little',signed=True)
q=79;n=q*q;L=lcm(*range(1,n+1))
W,J=exact_norm_dual(q,folded(n,q,L),fmpz_poly([1]))
assert W%317==0 and (W//317)%317
assert W.gcd(J)==1
lo=1
for p in primerange(2,n+1):lo*=p
assert W.gcd(lo)==317 and not (W//317).is_square()
with Path('relative-6241.bin').open('rb') as f:
 assert get(f)==q
 U,V=(fmpz_poly([get(f) for _ in range(get(f))]) for _ in range(2))
 assert not f.read(1)
F=Packet(q).phi
# Independently verify relative products and all first derivative
# terms at four roots in each of three completely split fields.
def ev(a,x,p):
 r=0
 for t in reversed(a):r=(r*x+t)%p
 return r
cnt=0
for z in (37447,112339,137303):
 assert isprime(z) and (z-1)%n==0
 r=pow(int(primitive_root(z)),(z-1)//n,z)
 assert pow(r,n,z)==1 and pow(r,q,z)!=1
 co=[L%z]+[(L//j)%z for j in range(1,n+1)]
 u=[int(v)%z for v in U.coeffs()]
 v=[int(v)%z for v in V.coeffs()]
 for i in (1,2,7,18):
  root=pow(r,i,z);y=pow(root,q,z)
  value,jet=1,0
  for j in range(q):
   a=ev(co,root,z)
   value,jet=value*a%z,(jet*a+value)%z
   root=root*y%z
  assert (value,jet)==(ev(u,y,z),ev(v,y,z))
  cnt+=1
print('independent original-product split checks',cnt,flush=True)
p=317
f=nmod_poly([int(s)%p for s in F.coeffs()],p)
u=nmod_poly([int(s)%p for s in U.coeffs()],p)
assert f.gcd(u)==1
print('exceptional pivot 317: upper norm unit',flush=True)
M=W//317;T=CompositeCut(M)
f=T.R(F.coeffs());u=T.R(U.coeffs())
a,b=f,u
s,t=T.R(1),T.R(0);v,w=T.R(0),T.R(1)
try:
 while b:
  k,r=T.division(a,b)
  a,b=b,r
  s,t=t,T.trim(s-k*t)
  v,w=w,T.trim(v-k*w)
  if T.steps%10==0:print('main pivot',T.steps,b.degree(),flush=True)
 assert a.degree()==0
 norm=T.lift_inv(a[0])
 s,v=T.trim(s*norm),T.trim(v*norm)
 assert not T.trim(s*f+v*u-T.R(1))
 print('COMPLETE coprime lower and upper norms; exact projected Bezout',T.steps,flush=True)
 print('exact lower packet stripped 317: nonsquare',not (W//317).is_square(),flush=True)
except Nonunit as e:
 raise AssertionError(('unexpected nonunit pivot',e.value.bit_length(),e.value))
