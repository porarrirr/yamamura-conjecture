"""Below-degree discriminant units without degree-n resultants.

The short residual roots are lifted in their individual unramified
fields. Geometric moments compress the actual harmonic coefficients.
"""
from math import comb, isqrt, lcm
from random import Random
from flint import fmpz_mod_poly_ctx, fmpz_poly, nmod_poly

from check_band2_zero_digit import band, leg, local_full, vp


def digits(n,p,k,g):
    a,P,b=band(n,p)
    q=p**k
    C=fmpz_mod_poly_ctx(q)
    F=C([int(t) for t in g.coeffs()])
    f=F.degree()
    X=C([0,1])%F

    def mul(x,y):
        return x*y%F

    # Raising a unit to p^L kills the mod-p^k principal unit part
    # for L>=k-1, and fixes the residue when f divides L.
    L=f*((k-1+f-1)//f)
    r=X.pow_mod(p**L,F)
    assert r.pow_mod(p**f,F)==r

    def moments(N,z,t):
        def append(A,B):
            a,x,u=A
            b,y,v=B
            w=[]
            powers=[pow(a,j,q) for j in range(t+1)]
            for j in range(t+1):
                h=sum((comb(j,i)*powers[j-i]*v[i] for i in range(j+1)),C(0))
                w.append(u[j]+mul(x,h))
            return a+b,mul(x,y),w

        E=(0,C(1),[C(0)]*(t+1))
        U=(1,z,[C(1)]+[C(0)]*t)
        while N:
            if N&1:
                E=append(E,U)
            N//=2
            if N:
                U=append(U,U)
        return E[2]

    out=C(P)
    for h in range(min(a,k-1)+1):
        x=r.pow_mod(p**(a-h),F)
        y=x.pow_mod(p,F)
        N=n//(P//p**h)
        A,b=divmod(N,p)
        z=k-h-1
        U=moments(A,y,z)
        V=moments(A+1,y,z) if b else U
        w=C(1)
        for j in range(1,min(p-1,N)+1):
            w=mul(w,x)
            v=pow(j,-1,q)
            B=V if j<=b else U
            W=sum((((-p)**i*pow(v,i+1,q))*B[i]
                    for i in range(z+1)),C(0))
            out+=p**h*mul(w,W)
    return [int(t) for t in out.coeffs()]


def direct_root(n,p,k,g):
    a,P,b=band(n,p)
    C=fmpz_mod_poly_ctx(p**k)
    F=C([int(t) for t in g.coeffs()])
    f=F.degree()
    X=C([0,1])%F
    L=f*((k-1+f-1)//f)
    r=X.pow_mod(p**L,F)
    out=C(0)
    for j in range(n,0,-1):
        v,u=vp(j,p)
        c=0 if a-v>=k else p**(a-v)*pow(u,-1,p**k)
        out=out*r%F+c
    return [int(t) for t in (out*r%F+P).coeffs()]


def direct_bands(n,p,k,g):
    a,P,b=band(n,p)
    q=p**k
    C=fmpz_mod_poly_ctx(q)
    F=C([int(t) for t in g.coeffs()])
    f=F.degree()
    X=C([0,1])%F
    L=f*((k-1+f-1)//f)
    r=X.pow_mod(p**L,F)
    out=C(P)
    for j in range(min(a,k-1)+1):
        w=C(1)
        z=r.pow_mod(p**(a-j),F)
        for h in range(1,n//(P//p**j)+1):
            w=w*z%F
            if h%p:
                out+=p**j*pow(h,-1,q)*w
    return [int(t) for t in out.coeffs()]


def saturated_unit(n,p,H,G,C):
    # If every nonzero short root is distinct and stationary, check
    # the exact regular product by its elementary derivative formula.
    b=H.degree()
    if b<2 or G.degree()!=b-1:
        return False
    r=b-1
    D=int(G.resultant(G.derivative()))*(-1)**(r*(r-1)//2)%p
    P1=int(G(1))
    assert D and P1
    U=(-1)**(r*(r-1)//2)*pow(n,r,p)*pow(pow(b,n-b+2,p)*P1*D,-1,p)%p
    assert U==C
    return True

def contact_polys(n,p,m=None):
    a,P,b=band(n,p)
    m=n if m is None else m
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    x=nmod_poly([0,1],p)
    G=H.gcd(x.pow_mod(m,H)-1)
    if int(G(1))==0:
        G=G//(x-1)
    O=G*(x-1)
    R=x.pow_mod(m,H*O)-1
    Q,J=divmod(R,O)
    assert J.is_zero()
    L=m-1-G.degree()
    h=int(H.leading_coefficient())
    C=int((H*pow(h,-1,p)).resultant(Q))*pow(h,L,p)%p
    C=C*(-1)**(L*H.degree())%p
    assert C
    return H,G,C



def log_order_over_residue(p,g,identity):
    if identity:
        return 1
    # The exceptional cubic angular term is only needed over the
    # prime field. Frobenius twisting does not change this zero test.
    x=nmod_poly([0,1],p)
    z=nmod_poly([1],p)
    log=nmod_poly([],p)
    for j in range(1,p):
        z=z*x%g
        log+=z*pow(j,-1,p)
    return 1 if log else (3 if g.degree()==1 else 2)


def local(n,p):
    assert isqrt(n)**2==n and n%2 and 3<=p<=n
    a,P,b=band(n,p)
    v,m=vp(n,p)
    H,G,C=contact_polys(n,p,m)
    # F_p^a acts by permutation on the regular tame residues. Their
    # wild copies raise their product to p^v, leaving it unchanged.
    value=m*C%p
    V=v-a*(n-1)
    hits=[]
    branches=[(g,False) for g,e in G.factor()[1] if e==1]
    assert sum(g.degree() for g,_ in branches)==G.degree()
    if v and int(H(1))==0:
        branches.append((nmod_poly([-1,1],p),True))
    for g,identity in branches:
        k=2
        while True:
            A=digits(n,p,k,g)
            if A:
                d=min(vp(c,p)[0] for c in A if c)
                break
            k*=2
        w=nmod_poly([c//p**d%p for c in A],p)
        f=g.degree()
        t=w.pow_mod((p**f-1)//(p-1),g)
        assert t.degree()==0 and int(t[0])
        u=int(t[0])
        if not identity:
            V+=d*f
            value=value*u%p
        if v:
            angle=log_order_over_residue(p,g,identity)
            for j in range(1,v+1):
                W=a+v-2*j+2-identity
                e=p**(j-1)*(p-1)
                V+=f*(e*d if d<=W else e*W+p**(j-1)*angle)
        hits.append((f,d,u))
    return V,value,hits


def checks():
    ct=0
    nonlin=0
    sat=0
    ram=0
    identity=0
    for n in (9,25,49,81,121,169,225,289,441):
        L=lcm(*range(1,n+1))
        W=int(fmpz_poly([1]*n).resultant(fmpz_poly([L]+[L//i for i in range(1,n+1)])))
        for p in (3,5,7,11,13,17,19,23,29,31,37,43,47,53,59):
            if p>n:
                continue
            D,U,hs=local(n,p)
            a,t=vp(L,p)
            w,u=vp(W,p)
            v,m=vp(n,p)
            assert D==v+w-a*(n-1), (n,p,D,v+w-a*(n-1),hs)
            assert U==m*u*pow(t,-(n-1),p)%p, (n,p,U,hs)
            H,G,C=contact_polys(n,p,m)
            ram+=v>0
            identity+=bool(v and int(H(1))==0)
            if not v:
                sat+=saturated_unit(n,p,H,G,C)
            for g,e in G.factor()[1]:
                assert digits(n,p,3,g)==direct_root(n,p,3,g)
                nonlin+=int(g.degree()>1)
            ct+=1
    print("exact full resultants against compressed local signatures",ct,
          "nonlinear branches",nonlin,"saturated",sat,
          "ramified/identity",ram,identity,flush=True)
    for n,p in ((25,11),(6889,2657),(3591025,11),(105287919361,59),
                (6579225,19),(113614281,19)):
        D,U,hs=local(n,p)
        d,u=hs[0][1:]
        assert len(hs)==1 and hs[0][0]==1
        V,T,_=local_full(n,p,d,u)
        assert (D,U)==(V,T)
    for s,p in ((1315485,811),(21883475,461),(138092796998468805865121295,131),
                 (138092796998468805865121295,211)):
        D,U,hs=local(s*s,p)
        print("actual short-band full replay",s,p,
              "band",band(s*s,p)[2],"valuation parity",D%2,"unit",U,"branches",hs,flush=True)

def nonsplit_controls():
    rng=Random(801)
    ct=0
    for p in (3,5,7,11,17):
        for f in (2,3,4):
            while True:
                g=nmod_poly([rng.randrange(p) for j in range(f)]+[1],p)
                factors=g.factor()[1]
                if len(factors)==1 and factors[0][0].degree()==f and factors[0][1]==1:
                    break
            for k in (2,3,4):
                for a in (1,2):
                    n=rng.randrange(p**a,2*p**a)
                    assert digits(n,p,k,g)==direct_root(n,p,k,g)
                    ct+=1
    print("independent nonlinear Teichmuller harmonic comparisons",ct,flush=True)

    # Actual Band-3 irreducible branch: norm parity alone is even.
    s,p=56871,179
    n=s*s
    a,P,b=band(n,p)
    assert b==3 and n%p
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    H,G,C=contact_polys(n,p)
    assert G.degree()==2 and saturated_unit(n,p,H,G,C)
    assert [(f.degree(),e) for f,e in G.factor()[1]]==[(2,1)]
    x=nmod_poly([0,1],p)
    assert x.pow_mod(801,G)==1 and all(x.pow_mod(801//q,G)!=1 for q in (3,89))
    z=direct_bands(n,p,2,G)
    assert z==digits(n,p,2,G) and all(c%p==0 for c in z)
    u0,u1=[c//p for c in z]
    quadratic=(u0*u0-u0*u1*3*pow(2,-1,p)+3*u1*u1)%p
    assert quadratic==10
    D,U,hits=local(n,p)
    assert D%2==0 and U==38 and leg(U,p)==-1 and hits==[(2,1,10)]
    assert U==8*pow(n,3,p)*quadratic*pow(1287*pow(3,n-2,p),-1,p)%p
    print("actual irreducible Band-3 witness",s,n,p,"a",a,
          "normalized residue coordinates",u0,u1,"unit",U,flush=True)

def general_tower_controls():
    rows=0
    q3=0
    for s,p in ((56871,179),(21883475,461),(1315485,811)):
        n=s*s
        a,P,b=band(n,p)
        H,G,_=contact_polys(n,p)
        D,U,hs=local(n,p)
        assert int(H(1)) and all(d<a for f,d,u in hs)
        for k in range(1,17):
            N=n*p**(2*k)
            E,V,hs0=local(N,p)
            assert E%2==D%2 and V==U and hs0==hs
            M=1<<(N.bit_length()-1)
            q3+=int(6*M<4*N<7*M)
            rows+=1
    print("whole local squareclasses stable on ramified tower returns",
          rows,"strict Q3",q3,flush=True)


if __name__=="__main__":
    checks()
    nonsplit_controls()
    general_tower_controls()
