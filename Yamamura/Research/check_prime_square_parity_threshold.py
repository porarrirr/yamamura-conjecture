"""Exact replay of parity-reduced real relative matching, not a universal proof."""
from itertools import product
from math import lcm
from sympy import Poly, Symbol, ZZ, cyclotomic_poly, resultant, primerange
from sympy.polys.factortools import dup_zz_hensel_lift
import warnings
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings('ignore', category=SymPyDeprecationWarning)
X = Symbol('X')


def vp(a, p):
    assert a != 0
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def mul(a, b):
    n = len(a)
    c = [0]*n
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[(i+j)%n] += x*y
    return c


def subst(a, k):
    c = [0]*len(a)
    for i,x in enumerate(a):
        c[(i*k)%len(a)] += x
    return c


def actual(q):
    n=q*q; m=(q-1)//2; L=lcm(*range(1,n+1))
    A=[L+L//n]+[L//j for j in range(1,n)]
    B=mul(A, subst(A,-1))
    a=[sum(B[j::q]) for j in range(q)]
    w=[1]+[0]*(n-1)
    for k in range(q):
        w=mul(w,subst(B,1+k*q))
    for j in range(1,q):
        assert len(set(w[j::q]))==1
    c=w[::q]
    T=[Poly(2,X),Poly(X,X)]
    for j in range(2,m+1):
        T.append(Poly(X,X)*T[-1]-T[-2])
    psi=Poly(1,X)+sum(T[1:m+1],Poly(0,X))
    def real(v):
        assert all(v[j]==v[-j] for j in range(1,q))
        return Poly(v[0],X)+sum((v[j]*T[j] for j in range(1,m+1)),Poly(0,X))
    a,c=real(a),real(c)
    U,V=(int(resultant(psi.as_expr(),z.as_expr(),X)) for z in (a,c))
    ap=sum(A[j]*X**j for j in range(n))
    assert U==int(resultant(cyclotomic_poly(q,X),ap,X))
    assert V==int(resultant(cyclotomic_poly(n,X),ap,X))
    assert U>0 and V>0 and U%q and V%q
    return psi,a,c,T,U,V


def local(psi,a,c,T,U,V,p):
    u,v=vp(U,p),vp(V,p)
    k=max(u,v)+1
    fac=Poly(psi,X,modulus=p).factor_list()[1]
    assert all(e==1 for g,e in fac)
    f=fac[0][0].degree()
    assert all(g.degree()==f for g,e in fac)
    polys=dup_zz_hensel_lift(p,[int(x) for x in psi.all_coeffs()],
          [[int(x) for x in g.monic().all_coeffs()] for g,e in fac],k,ZZ)
    lifted=[Poly.from_list(g,X,domain=ZZ) for g in polys]
    def vals(z):
        z=Poly(z,X,domain=ZZ)
        out=[]
        for g in lifted:
            rem=z.rem(g)
            coeff=[int(x)%(p**k) for x in rem.all_coeffs()]
            vv=min((vp(x,p) for x in coeff if x),default=k)
            assert vv<k
            out.append(vv)
        return out
    av,bv=vals(a),vals(c)
    assert f*sum(av)==u and f*sum(bv)==v
    allmatch=0; raw=0; shifts=[]
    for t in T[1:]:
        avs=vals(a.compose(t).rem(psi))
        assert sorted(avs)==sorted(av)
        overlap=sum((i%2)*(j%2) for i,j in zip(avs,bv))
        depth=sum(min(i,j) for i,j in zip(avs,bv))
        assert overlap<=depth
        # threshold method, without prime-ideal factorization beyond the mod-p factors
        threshold=sum(sum(i>h and j>ell for i,j in zip(avs,bv))*(-1)**(h+ell)
                      for h in range(max(avs,default=0)) for ell in range(max(bv,default=0)))
        assert threshold==overlap
        allmatch+=f*overlap; raw+=f*depth; shifts.append(overlap)
    assert allmatch==f*f*sum(i%2 for i in av)*sum(j%2 for j in bv)
    assert allmatch<=raw and allmatch%2==(u%2)*(v%2)
    return f,u,v,av,bv,allmatch,raw,shifts


def synthetic():
    count=0
    for k in range(1,5):
        for a in product(range(4),repeat=k):
            for b in product(range(4),repeat=k):
                r=sum(x%2 for x in a); s=sum(x%2 for x in b)
                z=sum(sum(a[(j-i)%k]%2*(b[j]%2) for j in range(k)) for i in range(k))
                raw=sum(sum(min(a[(j-i)%k],b[j]) for j in range(k)) for i in range(k))
                assert z==r*s and z<=raw and z%2==sum(a)%2*(sum(b)%2)
                count+=1
    return count


if __name__=='__main__':
    print('synthetic',synthetic())
    cases=0; nonsplit=0; nonzero=0
    for q in (3,5,7):
        a=actual(q)
        print('q',q,'norm bits',a[-2].bit_length(),a[-1].bit_length())
        for p in primerange(2,200):
            if p==q: continue
            row=local(*a,p); cases+=1
            nonsplit+=row[0]>1; nonzero+=bool(row[1] or row[2])
            if row[1] or row[2]: print('p',p,row)
    print('actual rows',cases,'nonsplit',nonsplit,'nonzero',nonzero)
