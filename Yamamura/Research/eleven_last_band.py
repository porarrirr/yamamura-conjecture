#!/usr/bin/env python3
"""Exact certificates for the 11-adic last-band square-class candidate."""
from math import isqrt
from itertools import product
import sys
import sympy as S

P=11
X=S.symbols('x')

def vp(x,p=P):
    assert x
    a=0
    while x%p==0:
        a+=1; x//=p
    return a

def qpower(n,p=P):
    e,q=0,1
    while q*p<=n: e,q=e+1,q*p
    return e,q

def coeffs(n,K):
    e,q=qpower(n); M=P**K
    return [q%M]+[P**(e-vp(k))*pow(k//P**vp(k),-1,M)%M for k in range(1,n+1)]

def cube_eval(c,M):
    u=[0,0,0]
    for k,x in enumerate(c): u[k%3]=(u[k%3]+x)%M
    return ((u[0]-u[2])%M,(u[1]-u[2])%M)

def norm(a,b): return a*a-a*b+b*b

def digit_table(e,r):
    c=[0]*3
    c[0]=P*int(e==1)
    for i in range(1,11): c[i%3]+=pow(i,-1,P**2)
    for j in range(1,111+r):
        if j%P: c[-j%3]+=P*pow(j,-1,P)
    a,b=cube_eval(c,P**2)
    assert a%P==b%P==0
    return norm(a//P,b//P)%P

TABLE=[[2,7,1,8,5,2,10,2,5,7,2],[10,2,2,2,4,10,9,7,6,2,10]]

def harmonic_tree():
    # Precision starts at 11^8 and drops by one at each division by 11.
    M=P**8
    nodes=[(10,sum(pow(k,-1,M) for k in range(1,11))%M)]
    layers=[]
    while nodes:
        assert all(h and h%P==0 for _,h in nodes)
        layers.append([(d,vp(h),(h//P)%P) for d,h in nodes])
        M//=P; nxt=[]
        for d,h in nodes:
            base=P*d
            u=sum(pow(k,-1,M) for k in range(1,base+1) if k%P)%M
            for r in range(P):
                if r: u=(u+pow(base+r,-1,M))%M
                z=(h//P+u)%M
                if z%P==0: nxt.append((base+r,z))
        nodes=nxt
    assert layers==[[(10,2,0)],[(110,1,6),(113,1,6),(117,1,8),(120,1,6)],[(1291,1,8),(1293,1,3)],[(14205,1,9),(14207,1,6)]]
    assert all(v==1 and u!=10 for L in layers for d,v,u in L if d%2)
    return layers

def poly(c,p=P): return S.Poly.from_list(list(reversed(c)),X,modulus=p)
def modres(f,g,p):
    # Independent Euclidean resultant over F_p; no integer resultant reductions.
    out=1
    if f.is_zero or g.is_zero: return 0
    while g.degree()>0:
        m,n=int(f.degree()),int(g.degree())
        if m*n%2: out=-out
        r=f.rem(g)
        if r.is_zero: return 0
        out=out*pow(int(g.LC())%p,m-int(r.degree()),p)%p
        f,g=g,r
    return out*pow(int(g.LC())%p,int(f.degree()),p)%p

def H(p): return poly([0]+[pow(k,-1,p) for k in range(1,p)],p)

def check_orders():
    f=H(11)
    factors=[(X,1),(X-1,1),(X*X+X+1,3),(X*X-3*X+3,60),(X*X-X+1,6),(X*X-X+4,60)]
    v=S.Poly(-1,X,modulus=11)
    for z,k in factors:
        g=S.Poly(z,X,modulus=11);v*=g
        if k>1:
            a=S.Poly(1,X,modulus=11); x=S.Poly(X,X,modulus=11)
            for j in range(1,k+1):
                a=(a*x).rem(g)
                assert (a==1)==(j==k)
            if k%2==0: assert (x**(k//2)).rem(g)==-1
    assert v==f

def check_general_trace():
    count=0
    for p in [3,5,7,11,13,17,19,23,29,31,37,41,43]:
        h=H(p)
        for d in range(1,102,2):
            if d%p==0: continue
            R=modres(poly([1]*d,p),h,p)
            assert R==0 or pow(d*R%p,(p-1)//2,p)==1,(p,d,R)
            count+=1
    return count

def det_mod(mat,M,p=P):
    # Gaussian elimination over Z/p^K, pivot of minimal valuation in the
    # entire remaining block. Division is only by a certified common p-power.
    A=[list(r) for r in mat]; N=len(A); ans=1
    for i in range(N):
        best=None; vbest=10**9
        for j in range(i,N):
            for k in range(i,N):
                u=A[j][k]
                if u:
                    v=vp(u,p)
                    if v<vbest: best=(j,k);vbest=v
                    if vbest==0:break
            if vbest==0:break
        if best is None:return 0
        j,k=best
        if j!=i:A[i],A[j]=A[j],A[i];ans=-ans
        if k!=i:
            for row in A:row[i],row[k]=row[k],row[i]
            ans=-ans
        pivot=A[i][i];ans=ans*pivot%M
        if not ans:return 0
        g=p**vbest; inv=pow(pivot//g,-1,M//g)
        for j in range(i+1,N):
            assert A[j][i]%g==0
            fac=A[j][i]//g*inv%(M//g)
            if fac:
                for k in range(i+1,N): A[j][k]=(A[j][k]-fac*A[i][k])%M
            A[j][i]=0
    return ans%M

def quotient_det(c,g,M):
    # g is monic. Compute the actual multiplication matrix, not a norm formula.
    d=len(g)-1; assert g[-1]==1 and d>0
    v=list(c)+[0]*max(0,d-len(c))
    nz=[(i,x) for i,x in enumerate(g[:-1]) if x]
    for j in range(len(v)-1,d-1,-1):
        z=v[j]%M
        if z:
            for i,x in nz:v[j-d+i]=(v[j-d+i]-z*x)%M
    v=v[:d];cols=[]
    for k in range(d):
        cols.append(v);z=v[-1];v=[0]+v[:-1]
        if z:
            for i,x in nz:v[i]=(v[i]-z*x)%M
    return det_mod(list(zip(*cols)),M)

def t_val(n):
    for K in range(1,20):
        u=sum(coeffs(n,K))%(P**K)
        if u:return vp(u)
    raise AssertionError('precision exceeded')

def predicted(n):
    e,q=qpower(n);a=vp(n);d=n//P**a
    assert n%4==1 and 10*q<=n<11*q
    r=n//(q//P)-110
    unit=TABLE[int(e>1)][r] if n%3==0 else 1
    t=t_val(n) if a else 0
    assert not a or t<=e-a+1
    valuation=(P**a-1)*t + (2*P**a if n%3==0 else 0)
    return a,e,d,t,valuation,unit

def main():
    check_orders(); print('root orders passed')
    assert [[digit_table(e,r) for r in range(11)] for e in [1,2]]==TABLE
    print('norm table',TABLE)
    print('harmonic tree',harmonic_tree())
    print('general trace unit checks',check_general_trace())
    # Direct scalar summation, independent of two-digit compression.
    scalar=0; witnesses=0; complementary=0
    for e in [1,2,3]:
        q=P**e
        for r in range(11):
            lo=(110+r)*(q//P); hi=(111+r)*(q//P)
            candidates=[n for n in range(lo,min(hi,lo+120)) if n%12==9]
            for n in candidates[:2]:
                a,b=cube_eval(coeffs(n,2),P**2)
                assert a%P==b%P==0 and norm(a//P,b//P)%P==TABLE[int(e>1)][r]
                scalar+=1
            # Verify square degrees whenever the root interval contains one.
            for s in range(isqrt(lo-1)+1,isqrt(hi-1)+1):
                if s%2==1 and s%3==0:
                    n=s*s;a,b=cube_eval(coeffs(n,2),P**2)
                    assert norm(a//P,b//P)%P==TABLE[int(e>1)][r]
                    witnesses+=int(pow(TABLE[int(e>1)][r],5,P)==10)
                    break
    # Direct complement resultant, and actual ramified block determinants.
    for n in [113,117,1221,1265,1309,13673,13689,14157,14399,14521]:
        if n%4!=1:continue
        a,e,d,t,v,unit=predicted(n)
        h=H(P)
        c=[1]*d if n%3 else [int(k%3==0) for k in range(d-2)]
        deg=len(c)-1
        # Ordinary long reduction by H, using only its ten coefficients.
        hc=[0]+[pow(k,-1,P) for k in range(1,P)]
        for k in range(deg,9,-1):
            z=c[k]*pow(hc[-1],-1,P)%P
            for i in range(11): c[k-10+i]=(c[k-10+i]-z*hc[i])%P
        f=poly(c[:10]); assert not f.is_zero
        z=pow(hc[-1],deg-int(f.degree()),P)*modres(f,h,P)%P
        assert z and pow(d*z%P,5,P)==1
        complementary+=1
        if a==1:
            K=(P-1)*t+1; M=P**K
            z=quotient_det(coeffs(n,K),[1]*P,M)
            assert vp(z)==(P-1)*t and pow(z//P**vp(z)%P,5,P)==1
            if n%3==0:
                K=2*P+1;M=P**K
                g=[0]*(2*P+1);g[0]=g[P]=g[2*P]=1
                z=quotient_det(coeffs(n,K),g,M)
                assert vp(z)==2*P and pow(z//P**vp(z)%P,5,P)==pow(unit,5,P)
    for n in [113,117]:
        a,e,d,t,v,unit=predicted(n);K=v+1;M=P**K
        z=quotient_det(coeffs(n,K),[1]*n,M)
        assert z and vp(z)==v and pow(d*(z//P**v)%P,5,P)==pow(unit,5,P)
    print('direct cube scalar checks',scalar,'square witnesses (one per available band)',witnesses)
    print('complement resultant checks',complementary,'full determinant checks 2; ramified block checks passed')
    print('Python',sys.version.split()[0],'SymPy',S.__version__)

if __name__=='__main__': main()
