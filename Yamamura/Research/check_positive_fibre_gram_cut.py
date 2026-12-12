#!/usr/bin/env python3
"""Exact above-degree real-fibre Gram cuts and an actual false positive."""
import argparse
from math import gcd, lcm
from time import monotonic
from flint import fmpq as Q, fmpz_poly as Z, nmod_poly, fmpq_poly as QP, fmpz


def gram(s):
    n = s*s
    L = lcm(*range(1, n+1))
    lower = [0]*s
    lower[0] = L
    block = [0]
    cur, diag = 0, L*L
    for j in range(1, n+1):
        v = L//j
        lower[j%s] += v
        cur += v
        diag += v*v
        if j%s == 0:
            block.append(cur)
    coef = [diag + 2*(L//n)*L]
    for k in range(1, s):
        d = k*(s-k)
        t = (L+block[k]+block[s-k]-block[s])*L
        assert t%d == 0
        coef.append(t//d)
    return Z(lower),Z(coef),L


def direct(s,L):
    weights = [L] + [L//j for j in range(1, s*s+1)]
    result = [0]*s
    for r in range(s):
        row = weights[r::s]
        for i,u in enumerate(row):
            for j,v in enumerate(row):
                result[(i-j)%s] += u*v
    return Z(result)


def coprime_part(a,D):
    a = abs(a)
    assert a
    while (g:=gcd(a,D))>1:
        a //= g
    return a


def cut(q):
    a,b,L = gram(q)
    f = Z([1]*q)
    R = int(f.resultant(a))
    S = int(f.resultant(b))
    assert R and S
    g = coprime_part(gcd(R,S),L)
    assert g==1, (q,g)
    print(f"q={q}: shared norm support above q^2 is empty ({R.bit_length()}, {S.bit_length()} bits)",
          flush=True)


def sum_balanced(lo,hi,n):
    if hi-lo<32:
        ans=Q(0)
        for j in range(lo,hi):
            ans+=Q(n+1-2*j,j*(n+1-j))
        return ans
    mid=(lo+hi)//2
    return sum_balanced(lo,mid,n)+sum_balanced(mid,hi,n)


def max_real_cut(q):
    n=q*q
    c=[]
    running=Q(1)
    for k in range(1,5):
        running+=sum_balanced((k-1)*q+1,k*q+1,n)
        c.append(running/(k*(q-k)))
    D=lcm(*(int(x.q) for x in c))
    g=0
    for x in c[1:]:
        g=gcd(g,int((x-c[0]).p))
    assert coprime_part(g,D)==1
    print(f"q={q}: first four off-diagonal coefficients exclude maximal real degree",
          flush=True)


def false_positive():
    q,p=5,149
    X=nmod_poly([0,1],p)
    h=nmod_poly([1,41,1],p)
    a=X%h
    assert h.factor()[1]==[(h,1)]
    assert p%(q*q)==q*q-1 and a.pow_mod(q,h)==1
    N=q*q
    F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,N+1)],p)
    assert F.gcd(X**N-1)==1
    _,B,_=gram(q)
    assert nmod_poly([int(v) for v in B],p)%h==0
    z=nmod_poly([0],p)
    def vec(sign):
        V=[z]*q
        for j in range(N+1):
            e,r=divmod(sign*j,q)
            c=pow(j,-1,p) if j else 1
            V[r]=(V[r]+c*a.pow_mod(e%q,h))%h
        return V

    def multiply(U,V):
        R=[z]*q
        for i,u in enumerate(U):
            for j,v in enumerate(V):
                k=(i+j)%q
                R[k]=(R[k]+u*v*(a if i+j>=q else 1))%h
        return R

    G=multiply(vec(1),vec(-1))
    m1=q*G[0]%h
    m2=q*multiply(G,G)[0]%h
    assert not m1 and m2==7
    assert (m1*m1-m2)*pow(2,-1,p)%h==71
    print("n=25,p=149: trace zero, second elementary moment 71, no contacts",flush=True)


def balanced(lo,hi,fn):
 if hi-lo<32:
  x=Q(0)
  for j in range(lo,hi): x+=fn(j)
  return x
 mid=(lo+hi)//2
 return balanced(lo,mid,fn)+balanced(mid,hi,fn)
def gramQ(q):
 n=q*q
 low=[]
 for r in range(q):
  if r==0:
   a=Q(1)+balanced(1,q+1,lambda i:Q(1,i*q))
  else:
   a=balanced(0,q,lambda i:Q(1,i*q+r))
  low.append(a)
 ss=[Q(0)]*(q//2+1)
 h=Q(1)
 for k in range(1,q//2+1):
  h+=sum_balanced((k-1)*q+1,k*q+1,n)
  ss[k]=h/(k*(q-k))
 diag=Q(1)+Q(2,n)+balanced(1,n+1,lambda j:Q(1,j*j))
 obj1=QP(low); obj2=QP([diag]+ss[1:]+ss[:0:-1])
 return obj1.numer(),obj2.numer(),int(obj1.denom())*int(obj2.denom())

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



def projected_cut(q,fs):
    A,B,D=gramQ(q)
    cyc=Z([-1]+[0]*(q-1)+[1])
    Ar=Z([A[0]]+[A[q-i] for i in range(1,q)])
    low=(A*Ar)%cyc
    for f in fs:
        a,b=period_pair(q,f,low,B)
        assert coprime_part(gcd(a,b),D)==1
        print(f"q={q}, real degree={f}: compressed trace norms separate "
              f"({a.bit_length()}, {b.bit_length()} bits)",flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--extended",action="store_true")
    opt=parser.parse_args()
    start=monotonic()
    for s in (3,5,7,9,15,21):
        _,b,L=gram(s)
        assert b==direct(s,L)
    false_positive()
    for q in (5,7,29,41,59,79,83,113):
        cut(q)
    for q in (59,83,167,239,643,677,7307):
        max_real_cut(q)
    projected_cut(29,(2,7))
    projected_cut(239,(17,))
    if opt.extended:
        projected_cut(239,(7,))
        max_real_cut(121607)
    print(f"elapsed: {monotonic()-start:.2f}s",flush=True)
