from math import lcm
from sympy import Poly, symbols, cyclotomic_poly, isprime
X=symbols('X')
def poly(expr,p): return Poly(expr,X,modulus=p)
def power(a,k,g,p):
    z=poly(1,p)
    while k:
        if k&1: z=(z*a).rem(g)
        a=(a*a).rem(g); k//=2
    return z
def geom(a,k,g,p):
    if k==0: return poly(1,p),poly(0,p)
    u,v=geom(a,k//2,g,p)
    w=(u*u).rem(g); z=(v*(1+u)).rem(g)
    if k%2: return (w*a).rem(g),(z+w).rem(g)
    return w,z
def band(p,m):
    g=poly(sum(pow(i,-1,p)*X**(i-1) for i in range(1,m+1)),p)
    if m==1: return g,1,0
    fs=g.factor_list()[1]
    M=lcm(*(p**f.degree()-1 for f,e in fs))
    r=next((e for f,e in fs if f.degree()==1 and f.eval(1)%p==0),0)
    return g,M,r
def char(a,p): return 0 if a%p==0 else (1 if pow(a%p,(p-1)//2,p)==1 else -1)
def rows(p,m,q):
    g,M,r=band(p,m)
    if m==1: return (1,1),(1,1),M,r
    x=poly(X,p); xq=power(x,q,g,p)
    _,h=geom(x,q,g,p); _,k=geom(xq,q,g,p)
    a=int(g.monic().resultant(h))%p; b=int(g.monic().resultant(k))%p
    return (a,b),(char(a,p),char(b,p)),M,r
def hard(n):
    t=1<<(n.bit_length()-1)
    return 6*t<=4*n<7*t
def leading(n,p):
    h=1
    while h*p<=n: h*=p
    return n//h
if __name__=='__main__':
    count=0; controls=[]
    for p in (3,5,7,11,13,17,19):
      for m in range(1,p):
        g,M,r=band(p,m)
        for eps in (1,-1):
          S=1 if eps==1 else ((-1)**r*pow(m,-1,p))%p
          for j in range(3):
            for k in (1,2):
              q=(eps*pow(p,j,M))%M+k*M if M>1 else 2*k+1
              if q%p==0 or q%2==0: continue
              (a,b),_,_,_=rows(p,m,q)
              t=pow(q,r,p)
              assert (a,b)==(t*S%p,t*pow(S,-1,p)%p),(p,m,q,eps,j,a,b)
              count+=1
    for p,m in ((3,2),(5,3),(7,3),(11,6),(13,5),(17,3),(19,8)):
      _,M,r=band(p,m)
      if char(m,p)!=-1: continue
      step=lcm(p,M,2)
      for q in range(step-1, min(step*100000,10**9),step):
        if q>p and isprime(q) and hard(q*q) and leading(q*q,p)==m:
          v,s,_,_=rows(p,m,q)
          assert s==(-1,-1)
          controls.append((p,m,q,v)); break
    direct=0
    for q in (3,5,7,11,13):
      for p in (3,5,7,11,13,17,19):
        if p==q: continue
        m=leading(q*q,p)
        if m<1 or m>=p: continue
        g,M,r=band(p,m)
        a,b=rows(p,m,q)[0]
        if m>1:
          for d,v in ((q,a),(q*q,b)):
            h=poly(cyclotomic_poly(d,X),p)
            w=int(g.monic().resultant(h.rem(g.monic())))%p
            assert v==w,(q,p,d,v,w)
            direct+=1
    print('PASS',count,'formula cells,',direct,'direct comparisons, hard prime controls:',controls)
