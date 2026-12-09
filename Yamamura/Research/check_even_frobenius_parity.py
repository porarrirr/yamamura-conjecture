from math import lcm
from sympy import symbols, resultant, cyclotomic_poly, isprime
from sympy.polys.galoistools import gf_factor, gf_pow_mod
from sympy.polys.domains import ZZ
x=symbols('x')

def vp(n,p):
    assert n != 0
    v=0
    while n%p==0:
        n//=p; v+=1
    return v

def data(n,p):
    assert n%4==1 and p%2 and isprime(p) and n%p==0
    a=vp(n,p); d=n//p**a; e=a
    while p**(e+1)<=n: e+=1
    b=n//p**e
    h=[pow(j,-1,p) for j in range(b,0,-1)]+[0]
    factors=[]
    for f,_ in gf_factor(h,p,ZZ)[1]:
        if len(f)==2 and f[1] in (0,p-1): continue
        if gf_pow_mod([1,0],d,f,p,ZZ)==[1]: factors.append(tuple(map(int,f)))
    K=e+a; M=p**K
    v=p**e
    for k in range(1,n+1):
        w=vp(k,p); v=(v+p**(e-w)*pow(k//p**w,-1,M))%M
    t=K if v%M==0 else vp(v,p)
    C=sum(t>=e+a-2*r+2 for r in range(1,a+1))
    return a,e,b,factors,t,C

def main():
    for n,p in [(9,3),(21,3),(25,5),(45,3),(49,7),(81,3),(105,5),(121,11),(125,5)]:
        a,e,b,fs,t,C=data(n,p)
        L=lcm(*range(1,n+1)); A=L+sum((L//k)*x**k for k in range(1,n+1))
        for r in range(1,a+1):
            R=int(resultant(cyclotomic_poly(p**r,x),A,x)); phi=(p-1)*p**(r-1)
            expected=min(phi*t,phi*(e+a-2*r+1)+p**(r-1))
            assert vp(R,p)==expected,(n,p,r,vp(R,p),expected)
        if all((len(f)-1)%2==0 for f in fs):
            R=int(resultant(sum(x**j for j in range(n)),A,x))
            assert vp(R,p)%2==C%2,(n,p)
        print('exact',n,p,'a,e,b,t,C',a,e,b,t,C,'factors',fs)
    for n,p in [(693,11),(1221,11),(1365,13),(2185,19),(4005,89)]:
        a,e,b,fs,t,C=data(n,p)
        assert fs and all((len(f)-1)%2==0 for f in fs) and (a+C)%2==1
        print('strict',n,p,'a,e,b,t,C',a,e,b,t,C,'factors',fs)
    assert data(45*89,89)[3] and data(45*89,89)[4]==0
if __name__=='__main__': main()
