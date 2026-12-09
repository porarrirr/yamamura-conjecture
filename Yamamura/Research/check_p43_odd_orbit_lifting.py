import sympy as sp
P=43
B={2:[41],3:[31],5:[31],6:[17],8:[36,24],10:[13],11:[36,9],13:[14],16:[40],22:[16],28:[15,35],29:[31],34:[15],35:[16],36:[17],37:[9],39:[31]}
C={6:[13251],16:[39753],22:[5679]}
LAST={(8,24):(37,37,7,25,26),(13,14):(3,9,17,17,1),(35,16):(3,9,29,21,2)}
def order(r):return next(k for k in range(1,P) if pow(r,k,P)==1)
def poly_pow(x,k,f):
 z=sp.Poly(1,x.gens[0],modulus=P)
 while k:
  if k&1:z=z*x%f
  x=x*x%f;k//=2
 return z

def factors():
 t=sp.Symbol('x');x=sp.Poly(t,t,modulus=P);one=sp.Poly(1,t,modulus=P)
 for m in range(1,P):
  h=sp.Poly(sum(pow(k,-1,P)*t**k for k in range(1,m+1)),t,modulus=P)
  c,fs=h.factor_list();prod=sp.Poly(c,t,modulus=P);roots=[];higher=[]
  for f,a in fs:
   prod*=f**a;d=f.degree()
   assert poly_pow(x,P**d,f)==x%f
   for q in sp.factorint(d):assert sp.gcd(f,poly_pow(x,P**(d//q),f)-x).degree()==0
   if d%2==0 or f==x or f==x-one:continue
   N=(P**d-1)//2
   if poly_pow(x,N,f)!=one:continue
   if d==1:roots.append(-int(f.nth(0))%P)
   elif m in B:
    for q in sp.factorint(N):
     while N%q==0 and poly_pow(x,N//q,f)==one:N//=q
    higher.append(N)
  assert prod==h and sorted(roots)==sorted(B.get(m,[]))
  if m in B:assert sorted(higher)==C.get(m,[])

def layer(r,mod,ends):
 period=order(r)*mod;z=pow(r,mod//P,mod)
 residues=sorted(set(k%period for k in ends));a={0:0};s=0;w=1;j=0
 for k in residues:
  for j in range(j+1,k+1):
   w=w*z%mod
   if j%P:s=(s+w*pow(j,-1,mod))%mod
  a[k]=s;j=k
 return [a[k%period] for k in ends]

def evaluate(r,h,prefixes):
 M=P**h;out=[0]*len(prefixes)
 for i in range(h):
  L=layer(r,P**(h-i),[k//P**(h-1-i) for k in prefixes]);out=[(a+P**i*b)%M for a,b in zip(out,L)]
 return out

def digits(k,h):return tuple((k//P**i)%P for i in range(h-2,-1,-1))
def tree():
 remaining={};table={};cells=0
 for m,rs in B.items():
  for r in rs:
   zeros=[m];rows=[]
   for h in range(2,7):
    if not zeros:break
    prefixes=[k*P+b for k in zeros for b in range(P)];cells+=len(prefixes)
    v=evaluate(r,h,prefixes);zeros=[k for k,a in zip(prefixes,v) if not a];rows.append([digits(k,h) for k in zeros])
   if zeros:remaining[m,r]=digits(zeros[0],6);assert len(zeros)==1
   table[m,r]=rows;print(m,r,order(r),rows)
 assert remaining==LAST
 return table,cells

def direct(n,e,r,h):
 mod=P**h;z=pow(r,P**(h-1),mod);v=P**e%mod;w=1
 for k in range(1,n+1):
  w=w*z%mod;t=k;a=0
  while t%P==0:t//=P;a+=1
  if e-a<h:v=(v+P**(e-a)*w*pow(t,-1,mod))%mod
 return v

if __name__=='__main__':
 factors();table,cells=tree();checks=0
 for m,rs in B.items():
  for r in rs:
   for b in [0,42]+[d[0] for d in table[m,r][0]]:
    k=m*P+b;n=k*P+17
    assert direct(n,2,r,2)==evaluate(r,2,[k])[0];checks+=1
 for m,s in [(34,463617),(35,470379),(2,113519)]:
  n=s*s;Q=1<<(n.bit_length()-1);assert s%2 and n%P and 6*Q<=4*n<7*Q and n//P**6==m
  r=B[m][0];assert n%order(r)==0 and evaluate(r,2,[n//P**5])[0]!=0
 print('PASS',len(B),sum(map(len,B.values())),cells,checks,sp.__version__)
