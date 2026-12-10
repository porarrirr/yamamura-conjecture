#!/usr/bin/env python3
"""Exact split residual shortlist and Newton-decimation controls."""
from argparse import ArgumentParser
from math import gcd,lcm
from random import Random
from subprocess import check_output
from flint import fmpz, fmpz_poly, fmpz_mod_poly_ctx, nmod_poly

def rows(b,Q):
    D=lcm(*range(1,b+1))
    return [fmpz_poly([D//k for k in range(r,b+1,Q)]) for r in range(1,Q+1)]

def bezout_controls():
    x=fmpz_poly([0,1])
    P=5*x*x+8*x+20
    Q=2*x*x+3*x+6
    assert (-2*x+17)*P+(5*x-42)*Q==88==2**3*11
    P=40*x**3+55*x*x+88*x+220
    Q=3*x**3+4*x*x+6*x+12
    assert (-93*x*x-814*x+5554)*P+(1240*x*x+10905*x-73422)*Q==340816==2**4*7*17*179
    assert [4*2<9,4*4<9]==[True,False]
    cases=[]
    for J in range(3):
        C=3**J
        q=1;i=0
        while q+2<C:
            deg=q+(q*q+1)//2
            cases.extend((J,i,t) for t in range(2,C,2) if deg*t<C*q)
            q*=3
            i+=1
    assert cases==[(2,0,2),(2,0,4),(2,1,2)]
    print("exact tiny shortlist and short/long Bezout rows",cases)

def coprime_controls():
    # Independent exact rational-content-removed row gcds; the proof of
    # existence is by irreducibility, not by testing these sample inputs.
    r=Random(20261210)
    opts=[(b,Q) for b in range(8,100) for Q in (3,5,7,9,11)
          if 2*b>=2*Q+Q*Q+1]
    cases=[(10,3),(13,3),(8,3),(9,3)]+r.sample(opts,72)
    for b,Q in cases:
        A=rows(b,Q)
        G=A[0]
        for P in A[1:]:
            G=G.gcd(P)
        assert G.degree()==0
        F=A[0]
        for s in range(b+1):
            B=sum((s**j*P for j,P in enumerate(A[1:])),fmpz_poly([]))
            if F.gcd(B).degree()==0:
                break
        else:raise AssertionError("no allowed combination")
        T=abs(int(F.resultant(B)))
        assert T>0
        bound_A=sum(abs(int(c)) for c in F.coeffs())
        bound_B=sum(abs(int(c)) for c in B.coeffs())
        assert T<=bound_A**B.degree()*bound_B**F.degree()
    print("independent exact coprime/resultant height checks",len(cases))

def compression_controls():
    count=0
    for q,i in ((3,1),(3,2),(3,3),(5,2),(7,2)):
        Q=q**i
        for b in (Q+(Q*Q+1)//2,Q+(Q*Q+1)//2+q-1):
            A=rows(b,Q)
            C=rows(q*b//Q,q)
            d=lcm(*range(1,b+1))
            c=lcm(*range(1,q*b//Q+1))
            for j in range(1,q+1):
                assert (Q//q)*c*A[(Q//q)*j-1]==d*C[j-1]
                count+=1
    print("exact compressed residue-row comparisons",count)

def order_exponent(z,p,E):
    if pow(z,3**E,p)!=1:
        return None
    while E and pow(z,3**(E-1),p)==1:
        E-=1
    return E

def split_candidate_scan(limit):
    out={}
    for E in range(4,limit+1,2):
        p=1+2*3**(E-2)
        if not fmpz(p).is_prime():
            continue
        C=fmpz_mod_poly_ctx(p)
        P=C([12,6,4,3])
        Z=[]
        for g,j in P.factor()[1]:
            if g.degree()==1:
                x=-int(g[0])*pow(int(g[1]),-1,p)%p
                k=order_exponent(x,p,E-2)
                if k is not None:
                    assert P(x)==0
                    Z.append((k,x))
        Z.sort()
        n=3**E;T=1<<(n.bit_length()-1)
        q3=6*T<4*n<7*T
        out[E]=(p,Z,q3)
        print("split candidate prime",E,"prime_digits",len(str(p)),
              "odd root exponents",[j for j,x in Z],"strict_Q3",q3)
    if limit==1000:
        assert list(out)==[4,6,8,18,32,56,62,134,182,322,698,784,824]
        assert {E:[d for d,_ in Z] for E,(_,Z,_) in out.items() if Z}=={
            18:[15,16],134:[132,132],322:[319],784:[779,782]}
        assert out[784][2]
    return out

def full_collision(rows,binary):
    p,Z,Q3=rows[18]
    assert not Q3 and p==86093443 and Z==[(15,41325464),(16,50500327)]
    E=18; n=3**E; m=p*p
    # A third root is rational but outside the odd-order group; the cubic
    # is exhausted, so every nonidentity n-th root is accounted for.
    roots=[41325464,50500327,22965465]
    C=nmod_poly([12,6,4,3],p)
    H=nmod_poly([3],p)
    for r in roots:
        H*=nmod_poly([-r,1],p)
    assert H==C and order_exponent(roots[-1],p,16) is None
    assert C(1)!=0
    want=[
        (50500327,16,7206673817898267,2843274697124350,33025450),
        (41325464,15,3247783919450884,5792630721442795,67283065),
    ]
    for a,k,u,v,w in want:
        assert u%p==a and pow(u,3**k,m)==1 and pow(u,3**(k-1),m)!=1
        assert v==p*w and 0<w<p
    if binary:
        raw=[tuple(map(int,x.split())) for x in check_output([binary]).decode().splitlines()]
        assert raw==want
        print("actual full normalized v_p=2 with distinct depth-one conductors",p)
    else:
        print("root/lift arithmetic only; use --collision-binary for independent depth-one values",p)

def finite_log(z,p):
    """Full finite logarithm from one binomial Fermat quotient."""
    M=p*p
    numerator=(1-pow(z,p,M)-pow(1-z,p,M))%M
    assert numerator%p==0
    return numerator//p

def depth_value(n,p,b,r):
    """Evaluate pF_n at the uniquely lifted odd-order root modulo p^2."""
    M=p*p
    d=(p-1)//2
    assert n==(2*b+1)*d and d>b and n//p==b and n<p*p
    assert pow(r,d,p)==1
    q=(pow(r,d,M)-1)//p
    R=(r-p*q*pow(d*pow(r,d-1,p),-1,p))%M
    assert R%p==r and pow(R,d,M)==1 and pow(R,n,M)==1
    # r has odd order, so a square root can be obtained by inverting 2
    # in the odd part of d, even if d itself is even.
    u=d
    while u%2==0:u//=2
    assert pow(r,u,p)==1
    s=pow(r,(u+1)//2,p)
    assert s*s%p==r
    tail=sum(pow(r,j,p)*pow(j,-1,p) for j in range(d-b+1,d+1))%p
    h=finite_log(s,p)+finite_log(-s,p)-tail
    Z=1+sum(pow(r,j,p) for j in range(b))*finite_log(r,p)+pow(r,b,p)*h
    V=(p*(Z%p)+sum(pow(R,p*j,M)*pow(j,-1,M) for j in range(1,b+1)))%M
    return R,V

def geom_mod(X,n,Q):
    C=Q.context()
    power,S,B,D=C.one(),C.zero(),X%Q,C.one()
    while n:
        if n&1:
            S=(S+power*D)%Q
            power=power*B%Q
        D=D*(1+B)%Q
        B=B*B%Q
        n//=2
    return S

def full_half_band(n,p,b):
    C=fmpz_mod_poly_ctx(p); X=C.gen()
    P=C([pow(j,-1,p) for j in range(1,b+1)])
    T=P.gcd(X.pow_mod(n,P)-1)
    if T(1)==0:
        T,r=divmod(T,X-1)
        assert r==0
    assert int(T.leading_coefficient())==1
    roots=[]
    if T.degree()>0:
        for g,e in T.factor()[1]:
            if g.degree()!=1:
                return ("nonsplit",T.degree())
            assert e==1
            roots.append((-int(g[0]))%p)
    else:
        assert T==1
    roots.sort()
    d=(p-1)//2
    assert all(pow(r,d,p)==1 for r in roots)
    depth=[depth_value(n,p,b,r) for r in roots]
    assert all(v%p==0 for _,v in depth)
    if any(v==0 for _,v in depth):
        return ("deeper",len(roots))
    s=len(roots)
    # Q_n=S_n/T. At 0, Q_n(0)=1/T(0); singular roots are
    # evaluated by the derivative, with their full H_b multiplicities.
    qdeg=n-1-s
    val=pow(pow(b,-1,p),qdeg,p)*pow(int(T(0)),-1,p)%p
    if b*qdeg%2:
        val=-val%p
    U=P
    for r,(R,v) in zip(roots,depth):
        mult=0
        while U(r)==0:
            U,rem=divmod(U,X-r)
            assert rem==0
            mult+=1
        assert mult>=1
        qr=(n%p)*pow(r,n-1,p)*pow((r-1)*int(T.derivative()(r)),-1,p)%p
        val=val*(v//p)*pow(qr,mult,p)%p
    if U.degree()>0:
        assert T.gcd(U).degree()==0
        W=geom_mod(X,n,U)*T.inverse_mod(U)%U
        assert W.degree()>=0
        prod=int(U.resultant(W))*pow(int(U.leading_coefficient()),-W.degree(),p)%p
        val=val*prod%p
    c=pow(val,(p-1)//2,p)
    assert c in (1,p-1)
    return (s,c==p-1,roots,depth)

def half_band_small_controls():
    tests,classes=0,0
    for p in (7,11,19,23,31,43,47):
        d=(p-1)//2
        M=p*p
        C=fmpz_mod_poly_ctx(p)
        X=C.gen()
        for b in range(1,min(d-1,4)+1):
            n=(2*b+1)*d
            S=C([1]*n)
            H=C([0]+[pow(j,-1,p) for j in range(1,b+1)])
            vals={}
            for r in range(1,p):
                if pow(r,d,p)!=1:
                    continue
                R,v=depth_value(n,p,b,r)
                value=p
                for k in range(1,n+1):
                    coefficient=pow(k//p,-1,M) if k%p==0 else p*pow(k%p,-1,p)
                    value=(value+pow(R,k,M)*coefficient)%M
                assert value==v
                vals[r]=v
                tests+=1
            result=full_half_band(n,p,b)
            if not isinstance(result[0],int):
                continue
            s,negative,rs,_=result
            T=C.one()
            agg=1
            for r in rs:
                T*=X-r
                agg=agg*(vals[r]//p)%p
            V,rem=divmod(S,T)
            assert not rem and s==T.degree()
            agg=agg*int(V.resultant(H))%p
            assert pow(agg,(p-1)//2,p)== (p-1 if negative else 1)
            classes+=1
    print("independent dense small half-band lifts and full angular classes",tests,classes)

def alternate_witness_784():
    n=3**784
    p=113
    assert fmpz(p).is_prime()
    assert 2*p**182<n<3*p**182
    a=(-2)%p
    g=(pow(a,n,p)-1)*pow(a-1,-1,p)%p
    assert g==71 and pow(g,(p-1)//2,p)==p-1
    print("same degree 3^784 separately certified nonsquare at p=113, Band 2 depth 182")

def check_actual_half_bands(S,max_E,sweep):
    for E in (18,134,322,784):
        if E not in S:continue
        p,Z,isq3=S[E]
        s,neg,rs,V=full_half_band(3**E,p,4)
        assert {r for j,r in Z}==set(rs)
        assert (s,neg)=={18:(2,True),134:(2,True),322:(1,False),784:(2,False)}[E]
        if E==18:
            H=dict(zip(rs,V))
            assert H=={50500327:(7206673817898267,2843274697124350),
                       41325464:(3247783919450884,5792630721442795)}
        print("fast exact full local class",E,"normalized valuation",s,"unit nonresidue",neg,flush=True)
    if not sweep:
        return
    out={}
    runs={}
    for k in range(2,max_E):
        p=1+2*3**k
        if not fmpz(p).is_prime():
            continue
        for J in range(1,sweep+1):
            E=k+J
            if E%2 or E>max_E:continue
            n=3**E
            T=1<<(n.bit_length()-1)
            if not 6*T<4*n<7*T:continue
            b=(3**J-1)//2
            if n//p!=b or n>=p*p:continue
            result=full_half_band(n,p,b)
            runs[E,J]=result[:2]
            if isinstance(result[0],int) and (result[0]%2 or result[1]):
                out[E,J]=result[:2]
    print("strict-Q3 half-band exact classes",len(runs),sorted(runs.items()))
    print("actual strict-Q3 local nonsquare witnesses",sorted(out.items()))
    if max_E==1000 and sweep==5:
        assert len(runs)==13 and len(out)==8
        assert out[786,4]==(1,True) and out[902,5]==(1,False)

def main():
    ap=ArgumentParser()
    ap.add_argument("--limit",type=int,default=1000)
    ap.add_argument("--collision-binary")
    ap.add_argument("--sweep",type=int,default=5)
    a=ap.parse_args()
    bezout_controls()
    coprime_controls()
    compression_controls()
    half_band_small_controls()
    alternate_witness_784()
    S=split_candidate_scan(a.limit)
    if 18 in S:
        full_collision(S,a.collision_binary)
    check_actual_half_bands(S,a.limit,a.sweep)

if __name__=="__main__":
    main()
