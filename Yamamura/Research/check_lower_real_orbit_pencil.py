#!/usr/bin/env python3
"""Exact trace-pair projections and the split norm-pencil alignment check."""
import argparse
from math import gcd, isqrt, lcm
from time import monotonic
from flint import fmpq as Q, fmpq_poly as QP, fmpz_poly as Z, fmpz, nmod_poly

def coprime_part(a,D):
    a=abs(a)
    assert a
    while (d:=gcd(a,D))>1:
        a//=d
    return a

def balanced(lo,hi,fn):
 if hi-lo<32:
  x=Q(0)
  for j in range(lo,hi): x+=fn(j)
  return x
 mid=(lo+hi)//2
 return balanced(lo,mid,fn)+balanced(mid,hi,fn)
def primitive(q):
 factors=[]
 u=q-1;d=2
 while d*d<=u:
  if u%d==0:
   factors.append(d)
   while u%d==0:u//=d
  d+=1
 if u>1:factors.append(u)
 return next(h for h in range(2,q)
             if all(pow(h,(q-1)//f,q)!=1 for f in factors))

def bareiss(A):
 d=len(A)
 prev=fmpz(1);sgn=1
 for k in range(d-1):
  j=next((j for j in range(k,d) if A[j][k]),None)
  if j is None:return 0
  if k!=j:
   A[k],A[j]=A[j],A[k]
   sgn=-sgn
  a=A[k][k]
  for i in range(k+1,d):
   for j in range(k+1,d):
    b=A[i][j]*a - A[i][k]*A[k][j]
    A[i][j]=b//prev
  prev=a
 return int(sgn*A[-1][-1])

def period_pair(q,f,l,b):
 t=(q-1)//(2*f)
 assert t*2*f==q-1
 g=primitive(q)
 cosets=[[pow(g,i+t*j,q) for j in range(2*f)] for i in range(t)]
 rev={a:i for i,c in enumerate(cosets) for a in c}
 # Multiplication by period alpha_i, stored with target index last.
 C=[]
 for A in cosets:
  rows=[]
  for B in cosets:
   s=[0]*t;zero=0
   for a in A:
    for y in B:
     k=(a+y)%q
     if k==0:zero+=1
     else:s[rev[k]]+=1
   assert all(x%(2*f)==0 for x in s)
   rows.append([x//(2*f)-zero for x in s])
  C.append(rows)
 def norm(v):
  arr=[int(v[i]) for i in range(q)]
  coord=[sum(arr[a] for a in c)//2-f*arr[0] for c in cosets]
  M=[[fmpz(sum(coord[k]*C[k][j][i] for k in range(t)))
               for j in range(t)] for i in range(t)]
  return bareiss(M)
 return norm(l),norm(b)


def lower(q):
 c=[]
 for r in range(q):
  if r:
   c.append(balanced(0,q,lambda i:Q(1,i*q+r)))
  else:
   c.append(1+balanced(1,q+1,lambda i:Q(1,i*q)))
 a=QP(c)
 cyc=Z([-1]+[0]*(q-1)+[1])
 A=a.numer()
 Ar=Z([A[0]]+[A[q-i] for i in range(1,q)])
 B=(A*Ar)%cyc
 Y=Z([0,1]+[0]*(q-3)+[1])
 C=(B*Y*Y)%cyc
 return A,B,C,int(a.denom())


def certify(q,fs):
 t=monotonic()
 A,B,C,D=lower(q)
 for f in fs:
  r,s=period_pair(q,f,B,C)
  assert coprime_part(gcd(r,s),D)==1
  print(f"q={q}, real degree={f}: no above-degree lower contact "
        f"({r.bit_length()}, {s.bit_length()} bits)",flush=True)
 print(f"q={q} checked in {monotonic()-t:.2f}s",flush=True)


def controls():
 # Two separate norms vanish, but the simultaneous ideal is a unit at 11.
 p=11
 roots=(4,7)
 a=[(x-4)%p for x in roots]
 b=[(x+4)%p for x in roots]
 assert a==[0,3] and b==[8,0]
 assert all((u or v) for u,v in zip(a,b))
 assert ((a[0]+b[0])*(a[1]+b[1]))%p==2

 # Integer-moment pencil respects exact depth, not merely vanishing:
 # an integral unramified split model with two real places of
 # min trace valuations 2 and 4.
 Q0=Z([11**4,11**2,11**8])
 Q1=Z([11**5,11**6,11**4])
 P=Q0*Q1
 c=0
 for z in P: c=gcd(c,int(z))
 assert c==11**6

 # Actual split positive control of #655, no new witness claim here.
 q,p=7,88725463
 A,B,_,D=lower(q)
 X=nmod_poly([0,1],p)
 phi=nmod_poly([1]*q,p)
 J=phi.gcd(nmod_poly([int(v) for v in A],p))
 assert J==X+25255410 and D%p
 R=int(Z([1]*q).resultant(A))
 assert R%p==0 and R%(p*p)
 r,_=period_pair(q,1,B,B)
 assert r%p==0 and r%(p*p)
 cyc=Z([-1]+[0]*(q-1)+[1])
 Y=Z([0,1]+[0]*(q-3)+[1])
 W=Y*Y%cyc
 Zj=B
 trace_gcd=0
 for j in range(3):
  tau=(q*int(Zj[0])-sum(int(c) for c in Zj))//2
  trace_gcd=gcd(trace_gcd,tau)
  Zj=Zj*W%cyc
 assert trace_gcd%p
 print("same-place and depth controls; actual split q=7 anchor has depth one but full Orbit pooling loses it",flush=True)


def isolated_239():
 q,p,a=239,25169569,4008621
 n=q*q
 assert all(p%j for j in range(2,isqrt(p)+1))
 assert p>n and p%q==1 and p%n==36329
 assert a!=1 and pow(a,q,p)==1
 X=nmod_poly([0,1],p)
 F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
 assert F.gcd(X**n-1)==X-a
 m=p*p
 w=pow(a,p,m)
 assert w==100335999039790 and pow(w,q,m)==1
 u=v=1
 for j in range(1,n+1):
  v=v*w%m
  u=(u+pow(j,-1,m)*v)%m
 assert u==317426548004449==p*12611521
 G=(X**n-1)//(X-1)
 regular=int((G//(X-a)).resultant(F))
 L=lcm(*range(1,n+1))%p
 assert regular==20416196 and L==20763637
 assert n*regular*12611521%p==700700
 assert pow(regular,(p-1)//2,p)==1
 assert pow(1-a,(p-1)//2,p)==1 and pow(L,(p-1)//2,p)==p-1
 print("239^2: p=25169569 has exactly one depth-one contact; odd rational valuation",
       flush=True)

if __name__=='__main__':
 parser=argparse.ArgumentParser()
 parser.add_argument('--extended',action='store_true')
 opt=parser.parse_args()
 controls()
 isolated_239()
 certify(239,(17,119))
 if opt.extended:
  certify(239,(7,))
  certify(643,(107,321))
  certify(677,(169,))
