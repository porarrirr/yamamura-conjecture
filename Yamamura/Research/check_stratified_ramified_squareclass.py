"""Whole local squareclasses without factoring the tame algebra."""
from math import lcm, isqrt
from flint import fmpz_poly, fmpz_mod_poly_ctx, nmod_poly
from sympy import primerange


def coeffs(F):
    return list(map(int,F.coeffs()))


def vp(a,p):
    assert a
    v=0
    while a%p==0:
        a//=p
        v+=1
    return v


def chrp(a,p):
    assert a%p
    return 1 if pow(a%p,(p-1)//2,p)==1 else -1


def seed(m,p,k,e,K):
    """p^(e+k) F_{m*p^k} in the cyclic tame algebra modulo p^K."""
    P=p**K
    W=[0]*m
    W[0]=pow(p,e+k,P)
    step=p**max(0,e+k-K+1)
    for j in range(1,m*p**k//step+1):
        a=vp(j,p)
        t=(step*j)%m
        c=(p**(e+k-a)//step)*pow(j//p**a,-1,P)
        W[t]=(W[t]+c)%P
    return W


def hensel_factor(A,F,T,p,K):
    if T.degree()==0:
        return A
    one,V,_=T.xgcd(F)
    assert one.is_one()
    U,W=fmpz_poly(coeffs(F)),fmpz_poly(coeffs(T))
    q=p
    for _ in range(1,K):
        err=A-U*W
        assert all(c%q==0 for c in coeffs(err))
        B=nmod_poly([c//q for c in coeffs(err)],p)
        dU=(B*V)%F
        dW,R=divmod(B-T*dU,F)
        assert R.is_zero() and dW.degree()<T.degree()
        U+=q*fmpz_poly(coeffs(dU))
        W+=q*fmpz_poly(coeffs(dW))
        q*=p
    assert all(c%q==0 for c in coeffs(A-U*W))
    return U


def classify_at(m,p,k,K):
    assert m%2 and p>=5 and m%p
    e=0
    while p**(e+1)<=m:
        e+=1
    n=m*p**k
    S=seed(m,p,k,e,K)
    C=sum(S)%p**K
    if C:
        vcenter=vp(C,p)-e
    elif K>=e+2*k:
        vcenter=2*k
    else:
        return None
    pure=min(k,max(0,vcenter//2))
    pureval=(p**(k-pure)-1)*vcenter+sum(
        p**(k-s)*((p-1)*(2*s-1)+1) for s in range(1,pure+1))
    H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,p)],p)
    A=fmpz_poly([1]*m)
    Ap=nmod_poly(coeffs(A),p)
    Z=Ap.gcd(H)
    X=nmod_poly([0,1],p)
    split=Z.gcd(X.pow_mod(p,Z)-X) if Z.degree()>0 else Z
    J=Z//split
    G=fmpz_poly(S)
    angle=(-1)**((n-1)//2)*m
    tame=-e*(m-1)
    mixed=0
    mixedval=0
    trace=[]
    def finish():
        val=k-k*(n-1)+tame+mixedval+pureval
        assert val%2==(k+tame+mixed+pure)%2
        return (val,chrp(angle,p)),(tame,mixed,pure,trace)

    for j in range(K):
        if A.degree()==0:
            break
        Ap=nmod_poly(coeffs(A),p)
        Gp=nmod_poly(coeffs(G),p)
        E=Ap.gcd(Gp)
        R=Ap//E
        if R.degree()>0:
            det=int(R.resultant(Gp))
            assert det%p
            angle=angle*det%p
            d=j-e
            f=R.degree()
            usum=f+R.gcd(Z).degree()+R.gcd(split).degree()
            a=min(k,max(0,(d-1)//2))
            mixedval+=(p**k-1)*d*f
            for s in range(1,a+1):
                mixedval+=p**(k-s)*(usum-(p-1)*(d-2*s)*f)
        tame+=E.degree()
        active=0
        if j>=e+2 and j-e<=2*k and (j-e)%2==0:
            active=E.degree()-E.gcd(J).degree()
            mixed+=active
        trace.append((j,E.degree(),active))
        if E.degree()==0:
            return finish()
        if j+1==K:
            return None
        U=hensel_factor(A,E,R,p,K-j)
        ring=fmpz_mod_poly_ctx(p**(K-j))
        V=coeffs(ring(coeffs(G))%ring(coeffs(U)))
        assert all(c%p==0 for c in V)
        G=fmpz_poly([c//p for c in V])
        A=U
    return finish()


def classify(m,p,k,limit=8):
    for K in range(1,limit+1):
        r=classify_at(m,p,k,K)
        if r is not None:
            return r
    return None


def class_only(record):
    v,u=record[0]
    return v%2,u


def stable_certificate(m,p,K):
    e=0
    while p**(e+1)<=m:
        e+=1
    k=max(2,2*((K-e+1)//2))
    base=classify_at(m,p,k,K)
    if base is None:
        return None
    result=class_only(base)
    for extra in (2,8):
        later=classify_at(m,p,k+extra,K)
        assert later is not None and class_only(later)==result
    return k,result


def exact(n,p):
    D=lcm(*range(1,n+1))
    F=fmpz_poly([D]+[D//j for j in range(1,n+1)])
    S=int(fmpz_poly([1]*n).resultant(F)) * n * (-1)**((n-1)//2)
    a,b=vp(S,p),vp(D,p)
    assert S
    return (a-b*(n-1),chrp(S//p**a*pow(D//p**b,1-n,p),p))


def q3(n):
    K=n.bit_length()-1
    return 3*2**K<=2*n and 4*n<7*2**K


def main():
    checked=0
    for p in (5,7,11,13,17,19):
        for k in range(1,4):
            for m in range(1, min(36,360//p**k+1),2):
                if m%p==0:
                    continue
                r=classify(m,p,k)
                assert r is not None and r[0]==exact(m*p**k,p),(m,p,k,r)
                checked+=1
    assert classify(7,11,2)[0]==exact(847,11)
    # Nontrivial deep center, formerly a packet-only result.
    deep=classify(475,11,4)
    assert deep is not None and deep[1][1]>=1
    deepstable=stable_certificate(475,11,6)
    assert deepstable==(4,(0,1))
    print("deep full and stable",deep,deepstable,flush=True)
    hit=unknown=angular=0
    seen=[]
    total=0
    odd=[]
    for p in primerange(5,32):
        for s in range(1,34,2):
            if s%p==0:
                continue
            m=s*s
            for k in (2,4,8):
                n=m*p**k
                if not q3(n):
                    continue
                total+=1
                r=classify(m,p,k,4)
                if r is None:
                    unknown+=1
                    continue
                v,sign=r[0]
                v%=2
                if p==5:
                    assert (v,sign)==(0,1)
                hit+=v!=0 or sign<0
                if v!=0:
                    odd.append((p,s,k,n,r[0],r[1][:3]))
                if (v,sign)==(0,-1):
                    angular+=1
                    if p not in [v[0] for v in seen]:
                        seen.append((p,s,k,n,r[1][:3]))
    stable=[]
    for p,s,_,_,_ in seen:
        for K in range(1,5):
            certificate=stable_certificate(s*s,p,K)
            if certificate:
                if certificate[1]==(0,-1):
                    stable.append((p,s,*certificate))
                break
    print("strict Q3 even-valuation unit anchors",seen)
    print("certified stable even-height nonsquare-unit towers",stable)
    assert stable_certificate(225,31,2)==(2,(1,1))
    print("strict Q3 odd valuations and stable odd tower",odd,(31,15,2,(1,1)))
    print("exact checks / strict Q3 rows / nonsquares / even-valuation units / unresolved",checked+1,total,hit,angular,unknown)


if __name__=="__main__":
    main()
