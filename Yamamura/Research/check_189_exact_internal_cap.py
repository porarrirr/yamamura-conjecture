"""Exact coefficient and symmetric gcd cap for the isolated 189 norm.

Default: the actual degree 1750329 (large integer arithmetic).
Pass 189 for a small independent control using the direct 108-degree resultant.
Requires python-flint 0.9 and SymPy; no external arithmetic certificates.
"""
from flint import fmpz, fmpq, fmpz_poly
from math import isqrt
import sys, time
n=int(sys.argv[1]) if len(sys.argv)>1 else 1750329
assert n>=189 and n%189==0
t0=time.monotonic()
def note(*args): print(round(time.monotonic()-t0,2),*args,flush=True)

def primes(bound):
 t=bytearray(b'\x01')*(bound+1);t[:2]=b'\x00\x00'
 for p in range(2,isqrt(bound)+1):
  if t[p]:t[p*p:bound+1:p]=b'\x00'*((bound-p*p)//p+1)
 return (i for i,b in enumerate(t) if b)
def prodtree(L):
 while len(L)>1:
  L=[L[i]*L[i+1] for i in range(0,len(L)-1,2)]+(L[-1:] if len(L)%2 else [])
 return L[0] if L else fmpz(1)
def hsum(a,b):
 if b-a<=32*189:
  return sum((fmpq(1,p) for p in range(a,b,189)),fmpq(0))
 k=((b-a)//189)//2
 m=a+189*k
 return hsum(a,m)+hsum(m,b)

D=[]
for p in primes(n):
 k=p
 while k*p<=n:k*=p
 D.append(fmpz(k))
D=prodtree(D);note('D bits',D.bit_length())
A=[fmpz(0)]*189
for a in range(1,190):
 s=hsum(a,n+1)
 # coefficient of root power a. a=189 includes the constant.
 assert D%s.denominator==0
 A[a%189]=(D//s.denominator)*s.numerator
A[0]+=D
note('A formed')
P=fmpz_poly.cyclotomic(63)
P189=fmpz_poly.cyclotomic(189)
w=fmpz_poly([0,1])
Ax=fmpz_poly(A)%P189
[a,b,c]=[fmpz_poly([Ax[i] for i in range(r,109,3)])%P for r in range(3)]
def mul(x,y):return (x*y)%P
def cube(x):return mul(mul(x,x),x)
W=(cube(a)+mul(w,cube(b))+mul(w*w,cube(c))-3*mul(w,mul(a,mul(b,c))))%P
note('norm to 63')
def conjugate(Y,g):
 q=[fmpz(0)]*63
 for j in range(len(Y)):q[j*g%63]+=Y[j]
 return fmpz_poly(q)%P
V=mul(W,conjugate(W,8));note('norm tau3')
V=mul(V,conjugate(V,55));note('norm tau7')
# K_63^P is the compositum E·Q(t), t=w^7+w^-7.
# Its cubic norm over E uses a 3x3 determinant, not a degree-36 product.
import sympy as s
J=(1,2,4,8,16,31,32,47,55,59,61,62)
eta=fmpz_poly([int(i in J) for i in range(63)])%P
t=(w**7+w**56)%P
ep=(fmpz_poly([1]),eta,mul(eta,eta))
tp=(fmpz_poly([1]),t,mul(t,t))
cols=[mul(ee,tt) for tt in tp for ee in ep]
M=s.Matrix([[int(q[i]) for q in cols] for i in range(36)])
I=M.T.rref()[1]
Minv=M[list(I),:].inv()
den=int(s.ilcm(*[x.q for x in Minv]))
C=[[int(u*den) for u in row] for row in Minv.tolist()]
coef=[sum((int(k)*V[i] for k,i in zip(row,I)),fmpz(0)) for row in C]
assert sum((u*q for u,q in zip(coef,cols)),fmpz_poly())==den*V
note('compressed odd field',den)
Eeq=fmpz_poly([-28,-21,0,1])
def em(x,y):return (x*y)%Eeq
a,b,c=[fmpz_poly(coef[i:i+3]) for i in (0,3,6)]
d=a+3*c
u=3*b-c
std=(em(a,em(d,d)-em(b,u))+
     em(c,em(b,d)-em(c,u))-
     em(b,em(b,b)-em(c,d)))%Eeq
coef=std.coeffs()
coef += [fmpz(0)]*(3-len(coef))
den=den**3
note('norm H via cubic determinant')
eta3=fmpz_poly([-28,-21,0,1]);sigma2=fmpz_poly([14,1,-1])
other=fmpz_poly([-14,-3,1])
std=fmpz_poly(coef)
# take numerators of conjugation with a scalar 4 for all three
def evalq(Q):
 return (4*coef[0]+2*coef[1]*Q+coef[2]*Q*Q)%eta3
e=[(std*4),evalq(other),evalq(sigma2)];note('E coordinates',den)
# Scalar denom 4*den has primes at most n.  Work with numerators only.
c1=((e[0]*e[1])%eta3)
s2=(c1+e[2]*(e[0]+e[1]))%eta3
norm=(c1*e[2])%eta3
assert len(s2)==1 and len(norm)==1
assert den==18**3 and n>=189 and norm[0]>0
for q in (199,211,223):
 from flint import nmod_poly
 num=nmod_poly([int(v%q) for v in Ax.coeffs()],q)
 mod=nmod_poly([int(v%q) for v in P189.coeffs()],q)
 assert (int(num.resultant(mod))*pow(4*den,3,q)-int(norm[0]%q))%q==0
if n<=1000:
 assert fmpz_poly.cyclotomic(189).resultant(Ax)*(4*den)**3==norm[0]
note('norm and cap input bits',norm[0].bit_length(),s2[0].bit_length())
cap=norm[0].gcd(s2[0]);note('cap bits',cap.bit_length(),str(cap) if cap.bit_length()<2000 else '')
# D contains every prime <=n. Repeated gcd stripping removes them to all depths.
assert cap>0
cnt=0
while cap!=1:
 g=cap.gcd(D)
 if g==1:break
 cap//=g;cnt+=1
 note('strip step',cnt,cap.bit_length())
note('rough cap bitlen',cap.bit_length(),str(cap) if cap.bit_length()<2000 else 'nontrivial')
if n==1750329:
 assert cap==1 and cnt==1
