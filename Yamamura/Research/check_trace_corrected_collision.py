"""Exact controls for actual harmonic trace correction; not degree coverage."""
from itertools import product
from math import gcd, isqrt, lcm
from sympy import Poly, cyclotomic_poly, symbols, Matrix, resultant, isprime
from sympy.matrices.normalforms import hermite_normal_form


def val(a,p):
    if a==0: return float('inf')
    a=abs(a); n=0
    while a%p==0: a//=p; n+=1
    return n


def scalar_controls():
    count=0
    for a,b,c,d in product(range(-3,4),repeat=4):
        A=a*b; B=c*d; S=a+b-c-d; T=A-B
        P=(a-c)*(a-d)*(b-c)*(b-d)
        assert P==T*T-S*T*(a+b)+S*S*A
        for p in (2,3,5,7):
            h=min(val(A,p),val(B,p)); i=min(val(P,p),val(T,p))
            if h==float('inf'): assert i==h; continue
            assert i==h+min(val(T,p)-h,2*val(S,p)); count+=1
    return count


def finite_control(q,p,g):
    n=q*q; assert isprime(p) and pow(g,n,p)==1 and pow(g,q,p)!=1
    vals=[]; coeff=[1]+[pow(k,-1,p) for k in range(1,n+1)]
    for j in range(n):
        z=pow(g,j,p); v=0
        for c in reversed(coeff): v=(v*z+c)%p
        vals.append(v)
    C=set(); R=set(); pairs_c=set(); pairs_r=set(); true=0; extra=0
    for i in range(q,n,q):
        for j in range(1,n):
            if j%q==0: continue
            a,b,c,d=vals[i],vals[-i],vals[j],vals[-j]
            A=a*b%p; B=c*d%p; S=(a+b-c-d)%p; T=(A-B)%p
            P=(a-c)*(a-d)*(b-c)*(b-d)%p
            assert P==(T*T-S*T*(a+b)+S*S*A)%p
            assert (P==T==0)==(A==B==0 or S==T==0)
            k=i//q*pow(j,-1,q)%q; k=min(k,q-k)
            pair=(k,min(i,n-i),min(j,n-j))
            if a==c: C.add(k); pairs_c.add(pair)
            if T==0: R.add(k); pairs_r.add(pair)
            true+=A==B==0; extra+=P==T==0 and A!=0
    return sorted(C&R),len(pairs_c&pairs_r),true,extra


def exact_ideals(q):
    # Compute ideal norm in full cyclotomic field using integral power basis.
    # For real generators this is the square of the real ideal norm.
    n=q*q; L=lcm(*range(1,n+1)); x=symbols('x')
    phi=Poly(cyclotomic_poly(n,x),x,domain='ZZ'); m=phi.degree()
    coeff=[L]+[L//k for k in range(1,n+1)]
    def ev(a):
        c=[0]*n
        for k,v in enumerate(coeff): c[(a*k)%n]+=v
        return Poly.from_list(c[::-1],x,domain='ZZ').rem(phi)
    def mul(a,b): return (a*b).rem(phi)
    def norm(a): return abs(int(resultant(phi,a.rem(phi))))
    def mat(a):
        cols=[]; xpoly=Poly(x,x,domain='ZZ')
        for _ in range(m):
            cols.append([int(a.nth(i)) for i in range(m)])
            a=mul(a,xpoly)
        return Matrix(cols).T
    def ideal_norm(a,b):
        H=hermite_normal_form(mat(a).row_join(mat(b)), D=norm(a))
        N=abs(int(H.det())); r=isqrt(N); assert r*r==N
        return r
    c,d=ev(1),ev(-1); result=[]
    for k in range(1,(q+1)//2):
        a,b=ev(q*k),ev(-q*k); A=mul(a,b); B=mul(c,d); S=a+b-c-d; T=A-B
        P=mul(mul(a-c,a-d),mul(b-c,b-d))
        assert (P-T*T+S*T*(a+b)-S*S*A).rem(phi).is_zero
        h=ideal_norm(A,B); i=ideal_norm(P,T)
        assert i%h==0 and norm(S)%(i//h)==0
        result.append((h,i,i//h))
    return result


if __name__=='__main__':
    print('scalar valuation controls',scalar_controls())
    for row in [(5,601,128),(7,491,42),(29,10093,4096),(29,33641,9880),(11,30493,30009)]:
        r=finite_control(*row); print('actual',row,r)
        assert r[1:]==(0,0,0)
        if row[0]==11: assert r[0]==[3]
        if row[0]==29: assert not r[0]
    for q in (3,5):
        print('exact real ideal norms',q,exact_ideals(q))
