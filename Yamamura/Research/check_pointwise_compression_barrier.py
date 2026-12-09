import sys, sympy as S, math
print(sys.version, S.__version__)
norm_cases=0; char_cases=0; factors_cases=0; small_cases=0
for s in range(3,24,2):
 n=s*s; P=[]
 for p in S.primerange(5,n//2+1):
  q=int(p)
  while 2*q<=n:
   if n<3*q: P.append(int(p)); break
   q*=int(p)
 m=3*math.prod(P); A=1+2*m*m
 assert A%24==19
 assert all(A%p==1 for p in P);char_cases+=len(P);norm_cases+=1
 if A.bit_length()<=60:
  d=math.prod(int(p) for p,v in S.factorint(A).items() if v%2)
  assert d%24==19 and all(p%8 in (1,3) for p in S.factorint(d));factors_cases+=1
  assert all(pow(d%p,(p-1)//2,p)==1 for p in P)
 if s==5:
  assert P==[11] and pow(2,n,11)==10;small_cases+=1
print('norm_cases',norm_cases,'local congruences',char_cases,'factored cases',factors_cases,'n=25',small_cases)
cases=eligible=small=noncomp=0
for s in [101,301,501,1001]:
 n=s*s
 for e in [1,2,3]:
  P=(n/2)**(1/e);H=min(n-1,math.floor(math.sqrt(P)))
  actual=0
  for p in S.primerange(5,int(P)+1):
   if not 2*p**e<=n<3*p**e: continue
   q=max(S.factorint(p-1))
   if q<=P**.55 or pow(2,(p-1)//q,p)==1: continue
   d=int(S.n_order(2,p)); assert d%q==0
   eligible+=1
   if min(n%d,(-n)%d)<=H:actual+=1
   if e==1 and q>2*s:
    assert all((s*s-a*a)%q for a in range(s));noncomp+=1
  cap=(2*H+1)*math.floor(math.log(2*n)/(.55*math.log(P)))*P**.45
  assert actual<=cap;small+=actual;cases+=1
print('compression bands',cases,'eligible',eligible,'short signed matches',small,'square noncompression primes',noncomp)
