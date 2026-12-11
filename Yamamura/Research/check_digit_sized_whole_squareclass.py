"""Degree-b tame filtration with closed wild valuation corrections."""
from math import lcm, isqrt
from flint import fmpz_poly, fmpz_mod_poly_ctx, nmod_poly


def coeffs(A):
    return list(map(int,A.coeffs()))


def peel(j,p):
    assert j
    v=0
    while j%p==0:
        j//=p
        v+=1
    return v,j


def legendre(j,p):
    assert j%p
    return 1 if pow(j%p,(p-1)//2,p)==1 else -1


def digits(n,p):
    m,k= n,0
    while m%p==0:
        m//=p
        k+=1
    e,b=0,m
    while b>=p:
        b//=p
        e+=1
    return m,k,e,b


def initial(p,m,b):
    X=nmod_poly([0,1],p)
    # Monic scalar multiple of H_b; its leading coefficient before scaling is 1/b.
    H=nmod_poly([0]+[b*pow(i,-1,p)%p for i in range(1,b+1)],p)
    A0,R=divmod(X.pow_mod(m,(X-1)*H)-1,X-1)
    assert R.is_zero()
    Z=H.gcd(A0)
    F=(X-1)*Z
    M,R=divmod(X.pow_mod(m,F*H)-1,F)
    assert R.is_zero()
    d=m-1-Z.degree()
    raw=int(H.resultant(M))*(-1)**(d*b)*pow(b,-d,p)%p
    assert raw
    return Z,raw


def lift_cyclic(m,p,Z,K):
    X=nmod_poly([0,1],p)
    Q,B=divmod(X.pow_mod(m,Z*Z)-1,Z)
    assert B.is_zero()
    one,V,_=Q.xgcd(Z)
    assert one.is_one()
    U=fmpz_poly(coeffs(Z))
    q=p
    for _ in range(1,K):
        ring=fmpz_mod_poly_ctx(q*p)
        A=ring([0,1]).pow_mod(m,ring(coeffs(U)))-1
        a=coeffs(A)
        assert all(c%q==0 for c in a)
        inc=(nmod_poly([c//q for c in a],p)*V)%Z
        U+=q*fmpz_poly(coeffs(inc))
        q*=p
    ring=fmpz_mod_poly_ctx(q)
    assert ring([0,1]).pow_mod(m,ring(coeffs(U)))==1
    return U


def coeff(j,p,E,P):
    a,u=peel(j,p)
    return p**(E-a)*pow(u,-1,P)%P


def seed(n,p,m,E,K,F=None):
    P=p**K
    t=max(0,E-K+1)
    last=n//p**t
    assert last<P
    if F is None:
        return (pow(p,E,P)+sum(coeff(j,p,E-t,P) for j in range(1,last+1)))%P
    ring=fmpz_mod_poly_ctx(P)
    Z=ring(coeffs(F))
    # Y=X^(p^E) on m-th roots; in the normalized band j is indexed by p^t.
    a=ring([0,1]).pow_mod(pow(pow(p,E-t,m),-1,m),Z)
    W=ring(0)
    for j in range(last,0,-1):
        W=((W+coeff(j,p,E-t,P))*a)%Z
    return fmpz_poly(coeffs(W+pow(p,E,P)))


def classify_at(n,p,K):
    assert n%2 and 5<=p<=n
    m,k,e,b=digits(n,p)
    Z,unit=initial(p,m,b)
    dZ=Z.degree()
    pure=0
    if k:
        C=seed(n,p,m,e+k,K)
        if C:
            v=peel(C,p)[0]-e
        elif K>=e+2*k:
            v=2*k
        else:
            return None
        a=min(k,max(0,v//2))
        pure=(p**(k-a)-1)*v+sum(p**(k-s)*((p-1)*(2*s-1)+1) for s in range(1,a+1))

    value=k-k*(n-1)+pure-e*(m-1)*p**k
    if dZ:
        X=nmod_poly([0,1],p)
        G1=nmod_poly([],p)
        if k:
            for j in range(p-1,0,-1):
                G1=((G1+pow(j,-1,p))*X)%Z
        Z0=Z.gcd(G1) if k else Z
        L=Z0.gcd(X.pow_mod(p,Z0)-X) if k and Z0.degree()>0 else Z0
        A=lift_cyclic(m,p,Z,K)
        B=seed(n,p,m,e+k,K,A)
        for j in range(1,K):
            assert all(t%p==0 for t in coeffs(B))
            B=fmpz_poly([t//p for t in coeffs(B)])
            B0=nmod_poly(coeffs(B),p)
            E=Z.gcd(B0)
            R=Z//E
            value+=Z.degree()*p**k
            if R.degree()>0:
                unit=unit*int(R.resultant(B0))%p
                d=j-e
                U=R.degree()+R.gcd(Z0).degree()+R.gcd(L).degree()
                a=min(k,max(0,(d-1)//2))
                for s in range(1,a+1):
                    value+=p**(k-s)*(U-(p-1)*(d-2*s)*R.degree())
            if E.degree()==0:
                break
            if E!=Z:
                A=lift_cyclic(m,p,E,K-j)
                ring=fmpz_mod_poly_ctx(p**(K-j))
                B=fmpz_poly(coeffs(ring(coeffs(B))%ring(coeffs(A))))
                Z=E
        else:
            return None
    return (value,legendre(unit*m*(-1)**((n-1)//2),p)),(b,dZ,K)


def classify(n,p,limit=5):
    for K in range(1,limit+1):
        r=classify_at(n,p,K)
        if r is not None:
            return r
    return None


def exact(n,p):
    C=lcm(*range(1,n+1))
    F=fmpz_poly([C]+[C//i for i in range(1,n+1)])
    U=int(fmpz_poly([1]*n).resultant(F))*n*(-1)**((n-1)//2)
    v,V=peel(U,p)
    w,W=peel(C,p)
    return v-(n-1)*w,legendre(V*pow(W,1-n,p),p)


def q3(n):
    K=n.bit_length()-1
    return 3*2**K<=2*n and 4*n<7*2**K


def giant(p,E,B,K,T,base,offset):
    lower=B*p**(E-K+1)
    u=isqrt(lower-1)+1
    u+=(base-u)%(2*T)
    u+=2*T*offset
    n=(u*p**12)**2
    assert len(str(n))>=380 and q3(n) and u%p
    assert u*u//p**(E-K+1)==B
    for q in (5,7,11,13,17,19,23,29):
        assert (lambda r:(r[0][0]%2,r[0][1]))(classify(n,q,3))==(0,1)
    ans=classify(n,p,K)
    assert ans and (ans[0][0]%2,ans[0][1])==(0,-1)
    return n,ans


def independent_giant_singular(n,p,K,poly):
    """Newton in a fixed unramified algebra, distinct from lifted factors."""
    P=p**K
    ring=fmpz_mod_poly_ctx(P)
    F=ring(poly)
    m,k,e,b=digits(n,p)
    y=ring([0,1]) % F
    # Iterate with the inverse derivative becoming exact at the root.
    for _ in range(K):
        error=y.pow_mod(m,F)-1
        y=(y-error*y*pow(m,-1,P))%F
    assert y.pow_mod(m,F)==1
    r=y.pow_mod(pow(pow(p,K-1,m),-1,m),F)
    w=ring(0)
    # Separate denominator valuation layers rather than the Horner feed.
    cutoff=n//p**(e+k-K+1)
    for t in range(K):
        for j in range(1,cutoff//p**t+1):
            if j%p:
                w=(w+p**(K-1-t)*pow(j,-1,P)*r.pow_mod(j*p**t,F))%F
    vals=coeffs(w)
    v=min(peel(c,p)[0] for c in vals if c)
    unit=nmod_poly([c//p**v for c in vals],p)
    return v,int(nmod_poly(poly,p).resultant(unit))


def main():
    ctr=0
    for p in (5,7,11,13,17,23):
        for n in range(3,130,2):
            if n<p or (n%p and n%10!=1):
                continue
            result=classify(n,p)
            assert result and result[0]==exact(n,p),(n,p,result,exact(n,p))
            ctr+=1
    for n,p in [(13689,11),(405769,7),(6765201,17),(6385729,19),(7676019336969,31),
                (216225,31),(207792225,31),(475*11**4,11)]:
        print("actual",n,p,classify(n,p,6),flush=True)
    assert classify(475*11**4,11,6)[0]==(-41650974,1)
    for p,E,B,K,T,base,i,F,digits10 in [
        (31,279,11039,3,27320912361600,585,20,[21,1],453),
        (37,219,492,2,4942058591614788,135,1,[12,7,1],383),
    ]:
        n,a=giant(p,E,B,K,T,base,i)
        assert len(str(n))==digits10 and a[1][1]==len(F)-1
        z,norm=independent_giant_singular(n,p,K,F)
        assert z==K-1
        m,k,e,b=digits(n,p)
        Z,raw=initial(p,m,b)
        assert coeffs(Z)==F and legendre(norm*raw*m,p)==-1
        v0=peel(seed(n,p,m,e+k,K),p)[0]-e
        assert v0<0 and z-e<0
        assert a[0][0]==k-k*(n-1)-e*(n-1)+z*Z.degree()*p**k
        print("giant",digits10,"decimal digits",p,a[1],"singular",z,norm,flush=True)
    print("exact original full resultants",ctr)


if __name__=="__main__":
    main()
