"""Exact checks for the half-degree angular reciprocity transfer.

Uses the real power basis for S=U+V and tests the tame local Hilbert
identity against independently lifted roots of X^2-tX+1.
"""
from functools import cache
from math import gcd, isqrt, lcm, prod
from random import Random
from sys import argv
from flint import fmpz_mat, fmpz_poly, nmod_poly
from sympy import (Symbol, cyclotomic_poly, divisors, factorint, jacobi_symbol,
                   mobius, n_order, primerange)

X = Symbol("X")


@cache
def basis(d):
    F = fmpz_poly(list(map(int,reversed(cyclotomic_poly(d,X,polys=True).all_coeffs()))))
    r = F.degree()//2
    t = fmpz_poly([0,1])
    C, P, Q = fmpz_poly([F[r]]), fmpz_poly([2]), t
    for j in range(1,r+1):
        C += F[r+j]*Q
        P,Q=Q,t*Q-P
    assert C.degree()==r and C[r]==1
    return F,C


def fold(A,d):
    out = [0]*d
    for i,a in enumerate(A):
        out[i%d] += a
    return out


def coeff_mod(A,m):
    return fmpz_poly([int(a)%m for a in A.coeffs()])


def coordinates(A,C,mod=None):
    t = fmpz_poly([0,1])
    U = V = fmpz_poly()
    for a in reversed(A):
        U,V = a-V,(U+t*V)%C
        if mod:
            U,V=coeff_mod(U,mod),coeff_mod(V,mod)
    return U,V


def normalized_weight_mod8(n,d):
    M = 1 << (n.bit_length()-1)
    k = M.bit_length()-1
    a = [0]*d
    a[-M%d] = M % 8
    for j in range(1,n+1):
        u,r=j,0
        while u%2==0:
            u//=2
            r+=1
        if k-r<3:
            a[(j-M)%d] += 2**(k-r)*pow(u,-1,8)
    return [x%8 for x in a]


def frobenius_trace(f,z):
    ans=0
    for _ in range(f.degree()):
        ans=(ans+z)%f
        z=z*z%f
    assert ans.degree()<=0
    return int(ans[0])


def division_reduce(poly,C,k):
    w = coeff_mod(poly%C,2*k)
    assert all(int(c)%k==0 for c in w.coeffs())
    return nmod_poly([int(c)//k for c in w.coeffs()],2)


def dyadic_data(n,d):
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M and M>=8 and n%d==0
    F,C=basis(d)
    B=normalized_weight_mod8(n,d)
    sparse=[0]*d
    for e,c in [(-3,4),(-2,2),(-1,4),(0,1),(1,4),(2,6)]:
        sparse[(e*(M//4))%d]+=c
    assert coeff_mod((fmpz_poly(B)-fmpz_poly(sparse))%F,8)==0
    U,V=coordinates(B,C,8)
    t=fmpz_poly([0,1])
    S=(U+V)%C
    D=(U*U+t*U*V+V*V)%C
    half_S=division_reduce(S-1,C,2)
    quarter_D=division_reduce(D-1,C,4)
    C2=nmod_poly(list(map(int,C.coeffs())),2)
    factors=C2.factor()[1]
    assert all(e==1 for f,e in factors)
    c=sum(frobenius_trace(f,half_S%f) for f,e in factors)%2
    assert c==int(mobius(d))%2
    sign=-1 if int(C.resultant(S))%4==3 else 1
    assert sign==(-1)**c
    V4=division_reduce(V,C,4)
    if d!=5:
        assert V4.gcd(C2)==1
    else:
        assert quarter_D%C2==1 and all(frobenius_trace(f,quarter_D%f)==0 for f,e in factors)
    return sign,tuple(frobenius_trace(f,quarter_D%f) for f,e in factors)


def leg(a,p):
    x=pow(a%p,(p-1)//2,p)
    assert x
    return -1 if x==p-1 else 1


def val(a,p):
    assert a
    m=0
    while a%p==0:
        m+=1
        a//=p
    return m,a


def hilbert(a,b,p):
    x,u=val(a,p)
    y,v=val(b,p)
    return leg(-1,p)**(x*y)*leg(u,p)**y*leg(v,p)**x


def lift_quadratic_root(z,t,p,M):
    m=p
    while m<M:
        assert (z*z-t*z+1)%m==0
        z+=m*((-(z*z-t*z+1)//m)*pow(2*z-t,-1,p)%p)
        m*=p
    return z


def tame_controls():
    rng=Random(7911330)
    counts=[0,0,0,0,0]
    for p in (3,5,7,11,17,31,43,67):
        H=p**14
        for t in range(p):
            if (t*t-4)%p==0:
                continue
            roots=[z for z in range(p) if (z*z-t*z+1)%p==0]
            z=lift_quadratic_root(roots[0],t,p,H) if roots else None
            for kind in range(4):
                for c in range(5):
                    a,b=rng.randrange(1,p),rng.randrange(1,p)
                    if kind==0 and z is not None:
                        a=((-b*z+p**(c+1))%H)
                    elif kind==1:
                        a,b=a,b*p**(c+1)
                    elif kind==2:
                        a=-b+p**(c+1)
                    m=rng.randrange(5)
                    U,V=p**m*a,p**m*b
                    if U+V==0:
                        continue
                    S,D=U+V,U*U+t*U*V+V*V
                    if not D:
                        continue
                    if val(D,p)[0]-2*m>=14:
                        continue
                    theta=1
                    if z is not None:
                        Z=(z,pow(z,-1,H))
                        for w in Z:
                            A=(a+w*b)%H
                            assert A
                            v,_=val(A,p)
                            theta*=leg(1-w,p)**v
                    assert theta==hilbert(D,S*V,p)*leg(2-t,p)**(val(S,p)[0]-m)
                    counts[min(kind,3) if z is not None else 4]+=1
    print("exact tame Hilbert swaps; split cases and inert",counts,flush=True)


def real_index(n,d):
    F,C=basis(d)
    L=lcm(*range(1,n+1))
    U,V=coordinates(fold([L]+[L//j for j in range(1,n+1)],d),C)
    G=abs(int(C.resultant(U).gcd(C.resultant(V))))
    if G==1:
        return 1
    # G*O is contained in the ideal; adding its rows preserves the index.
    r=C.degree()
    t=fmpz_poly([0,1])
    rows=[]
    for A in (U,V):
        A=coeff_mod(A,G)
        for _ in range(r):
            rows.append([A[j] for j in range(r)])
            A=coeff_mod((A*t)%C,G)
    rows += [[G*int(i==j) for j in range(r)] for i in range(r)]
    H=fmpz_mat(rows).hnf()
    assert all(H[i,j]==0 for i in range(r,H.nrows()) for j in range(r))
    return abs(int(prod(H[j,j] for j in range(r))))


def angular_below(n,d,omit=()):
    F,_=basis(d)
    C=list(map(int,F.coeffs()))
    L=lcm(*range(1,n+1))
    cuts=[]
    for p in primerange(3,n+1):
        if p in omit:
            continue
        power=p
        while power*p<=n:
            power*=p
        b=n//power
        H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
        g=H.gcd(nmod_poly(C,p))
        if g.degree()<=0:
            continue
        if d%p==0 or (p-1)%d:
            return None,[(p,b,int(g.degree()))]
        # In a split orbit the root is fixed by X -> X**power.
        factors=g.factor()[1]
        assert all(f.degree()==1 and e==1 for f,e in factors)
        mod = p**9
        for r,e in factors:
            z=-int(r[0])%p
            for i in range(1,9):
                m=p**i
                z += m*(-((z**d-1)//m)*pow(d*z**(d-1),-1,p)%p)
                z%=mod
            value=0
            for j in range(n,0,-1):
                value=(value*z+L//j)%mod
            value=(value*z+L)%mod
            v,_=val(value,p)
            cuts.append((p,z%p,v,leg(1-z,p)))
    ans=prod(a**v for _,_,v,a in cuts)
    return ans,cuts

def xn_mod(n,H,p):
    x=nmod_poly([0,1],p)%H
    z=nmod_poly([1],p)%H
    while n:
        if n&1:
            z=z*x%H
        x=x*x%H
        n//=2
    return z


def actual_primitive_local(n,p):
    assert n%2 and n%p and isqrt(n)**2==n
    A,a=1,0
    while A*p<=n:
        A*=p
        a+=1
    b=n//A
    if a:
        row=[0]+[pow(j,-1,p) for j in range(1,b+1)]
    else:
        row=[1]*(n+1)
        for j in range(2,n+1):
            row[j]=-(p//j)*row[p%j]%p
    H=nmod_poly(row,p)
    x=nmod_poly([0,1],p)
    if a:
        G=H.gcd(xn_mod(n,H,p)-1)
    else:
        G=H.gcd(nmod_poly([1]*n,p))
    if int(G(1))==0:
        G=G//(x-1)
    fac=G.factor()[1]
    assert all(g.degree()==1 and e==1 for g,e in fac)
    roots=[-int(g[0])%p for g,e in fac]
    mod=p*p
    def eval0(z):
        # Teichmuller lift, since these roots lie in the prime field.
        Z=pow(z,p,mod)
        if a:
            idx=range(n//(A//p),0,-1)
            co=lambda k: pow(k//p,-1,mod) if k%p==0 else p*pow(k,-1,mod)
        else:
            idx=range(n,0,-1)
            co=lambda k: pow(k,-1,mod)
        v=0
        for k in idx:
            v=(v*Z+co(k))%mod
        return (v*Z+A)%mod
    out=[]
    for z in roots:
        v=eval0(z)
        r=pow(z,-1,p)
        vr=eval0(r)
        assert v%p==0 and v and vr%p
        V=(v-vr)*pow(z-r,-1,p)%p
        S=(1-z)*V%p
        assert V and S and leg(S*V,p)==leg(1-z,p)
        d=int(n_order(z,p))
        out.append((z,d,v//p,leg(1-z,p)))
    out.sort()
    unit=None
    if a:
        # S_n/G modulo H from exact division after a modular exponent;
        # its resultant with H accounts for every regular geometric root.
        O=G*(x-1)
        R=xn_mod(n,H*O,p)-1
        K0,R0=divmod(R,O)
        assert R0.is_zero()
        deg_R=n-1-G.degree()
        # Using a monic H in the remainder resultant keeps the exact
        # leading-coefficient factor of the unreduced first polynomial.
        lc=int(H.leading_coefficient())%p
        monic=H*pow(lc,-1,p)
        C=(int(monic.resultant(K0))*pow(lc,deg_R,p)*
           (-1)**(deg_R*H.degree()))%p
        assert C
        E=n%p
        for _,_,u,_ in out:
            E=E*u%p
        unit=E*C%p
    return out,unit


def actual_angular_obstructions():
    cases=[(1315485**2,811),(138092796998468805865121295**2,131),
           (138092796998468805865121295**2,211),(327**2,213859)]
    expected={
        811: ([(558,135,623,1),(618,405,654,-1)],170),
        131: ([(9,65,69,1),(58,5,2,1)],108),
        211: ([(36,105,157,1),(188,5,200,1)],6),
        213859: ([(129298,35643,60269,1),(168354,35643,201986,1)],None),
    }
    for n,p in cases:
        out,u=actual_primitive_local(n,p)
        assert (out,u)==expected[p]
        if u is not None:
            assert leg(u,p)==1
        print("actual two primitive odd contacts",n,p,out,"full unit",u,flush=True)

def actual_angular_silent_witness():
    s,p=21883475,461
    n=s*s
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M and n//p**5==23
    out,u=actual_primitive_local(n,p)
    assert out==[(114,5,407,1)] and u==345
    assert [(1-pow(114,a,p))%p for a in range(1,5)]==[348,374,111,94]
    assert [x*x%p for x in (229,36,185,118)]==[348,374,111,94]
    print("actual private odd witness silent at every angular exponent",
          n,p,out,u,flush=True)


def signed_residue(x,m):
    r=x%m
    assert r in (1,m-1), (r,m)
    return 1 if r==1 else -1


def scalar_character_controls():
    """Mixed conductors, including ramified rational primes.

    Derive the real-residue degree from the tame cyclotomic component.
    Compare the product of the local Artin characters with the two rational
    prime-power sign tests, after removing the first conductor prime.
    """
    rng=Random(13301)
    ct=0
    for d in (15,21,33,35,45,63,77,105,135,147,225):
        z=list(factorint(d).items())
        q,j=z[0];r,k=z[1]
        u,v=int(q**j),int(r**k)
        for _ in range(20):
            T, H=1,1
            for p in rng.sample(list(primerange(3,90)),10):
                m=d
                while m%p==0:
                    m//=p
                assert m>1
                g=int(n_order(p,m))
                inert=g%2==0 and pow(p,g//2,m)==m-1
                f=g//2 if inert else g
                a=rng.randrange(5)
                T*=p**(f*a)
                H*=((-1)**((p**f-1)//2)*(-1 if inert else 1))**a
            a,S=val(T,int(q))
            ans=(-1)**((T-1)//2)*signed_residue(S,u)*signed_residue(pow(int(q),a,v),v)
            assert H==ans
            ct+=1
    print("real common-ideal scalar character models",ct,flush=True)


def q_unit_character_controls():
    ntest=0
    for q,n in [(5,25),(7,49),(29,841),(41,1681),(3,6561)]:
        M=1<<(n.bit_length()-1)
        assert 6*M<4*n<7*M
        L=lcm(*range(1,n+1))
        lam=L//M
        a,lp=val(lam,q)
        b=n//q**a
        H=sum(pow(j,-1,q) for j in range(1,b+1))%q
        assert H
        normalized=leg(-1,q)**a*leg(M*H,q)*int(jacobi_symbol(q,lp))
        actual=leg((L//q**a)*H,q)*(-1)**(((lam-1)//2)*((q-1)//2))
        assert normalized==actual
        ntest+=1
    print("actual prime-power ramified scalar checks",ntest,flush=True)


def compose(P,x,F):
    a=fmpz_poly()
    for c in reversed(P.coeffs()):
        a=(a*x+c)%F
    return a


def ramified_real_data(n,d,shift=0,twist=1):
    z=list(factorint(d).items())
    assert len(z)==1
    q,k=z[0]
    q=int(q)
    _,C=basis(d)
    e=C.degree()
    x=fmpz_poly([0,1])
    P=(-1)**e*compose(C,2-x,fmpz_poly([0]*(e+1)+[1]))
    assert P[e]==1 and P[0]==(-1)**e*q and all(P[j]%q==0 for j in range(e))
    eta=(-1)**(e+1)
    def vr(Y):
        R=(Y%P).coeffs()
        opts=[]
        for i,c in enumerate(R):
            if c:
                a,u=val(int(c),q)
                opts.append((e*a+i,u*eta**a%q))
        assert opts
        return min(opts)
    def to_delta(Z):
        return compose(Z,2-x,P)
    def minus(a,b):
        return a[0]-b[0],a[1]*pow(b[1],-1,q)%q
    def h(a,b):
        v,u=a
        w,s=b
        return leg(-1,q)**(v*w)*leg(u,q)**w*leg(s,q)**v
    L=lcm(*range(1,n+1))
    M=1<<(n.bit_length()-1)
    coeff=[L+shift]+[L//j for j in range(1,n+1)]
    t=fmpz_poly([0,1])
    original=fold(coeff,d)
    inverse=pow(twist,-1,d)
    input_row=[original[j*twist%d] for j in range(d)]
    U,V=coordinates(input_row,C)
    S=U+V
    sd,vd=vr(to_delta(S)),vr(to_delta(V))
    m=min(sd[0],vd[0])
    cA=sd[1] if sd[0]==m else vd[1]
    ramified_residual=int(sd[0]>vd[0])
    assert vr(to_delta(U*U+t*U*V+V*V))[0]==2*m+ramified_residual
    # Independently use the rotated normalized B with its q-adic denominator.
    lam=L//M
    a,lp=val(lam,q)
    lam_pair=e*a,lp*eta**a%q
    rot=[input_row[(i+M*inverse)%d] for i in range(d)]
    Ua,Va=coordinates(rot,C)
    S0, V0 = to_delta(Ua+Va), to_delta(Va)
    D0=to_delta(Ua*Ua+t*Ua*Va+Va*Va)
    sB,vB=minus(vr(S0),lam_pair),minus(vr(V0),lam_pair)
    dB=minus(vr(D0),(2*lam_pair[0],lam_pair[1]**2%q))
    lhs=h(dB,(sB[0]+vB[0],sB[1]*vB[1]%q))*h((1,1),sB)*int(jacobi_symbol(q,lp))
    rhs=leg(cA,q)*leg(-1,q)**m*(-1)**(((lam-1)//2)*((q-1)//2))
    assert lhs==rhs
    return m,ramified_residual,cA,rhs


def prime_power_full_controls():
    for n,d,c in ((25,5,0),(25,25,0),(49,7,0),(49,49,0),
                  (441,9,0),(13225,5,0),(13225,25,0),(6561,9,0),
                  (25,25,62899)):
        m,r,cq,s=ramified_real_data(n,d,c)
        if (n,d,c)==(25,25,62899):
            assert (m,r)==(12,1)
        for a in (2,d-1):
            ma,ra,qa,sa=ramified_real_data(n,d,c,twist=a)
            q=int(next(iter(factorint(d))))
            assert (ma,ra)==(m,r)
            assert sa==s*leg(a,q)**r
        print("ramified real-pivot swap",n,d,c,m,r,cq,s,flush=True)

def prime_power_forced_above():
    for n,d,q,expected in [(441,9,3,[]),
                           (13225,25,5,[(1951,144,1,1)])]:
        T=real_index(n,d)
        m,r,cq,k=ramified_real_data(n,d)
        assert r==0 and val(T,q)[0]==m
        t=T//q**m
        total=(-1)**(int(mobius(d))%2)*k*(-1)**((t-1)//2)*signed_residue(t,d)
        below,data=angular_below(n,d,omit=(q,))
        assert total==-1 and below==1 and data==expected
        print("prime-power above-degree marker",n,d,"index/depth",T,m,"below",data,flush=True)


def private_441(limit=10**7):
    n=441
    L=lcm(*range(1,n+1))
    coeff=[L]+[L//j for j in range(1,n+1)]
    norms={}
    for e in divisors(n):
        if e!=1:
            F,_=basis(e)
            A=fmpz_poly(fold(coeff,e))%F
            norms[e]=(F,A,int(F.resultant(A)))
    P=list(primerange(2,limit+1))
    for d,p0 in [(21,43),(9,1)]:
        F,A,W=norms[d]
        assert W>0 and W%p0==0
        if p0!=1:
            assert val(W,p0)[0]==1
        Q=W//p0
        assert isqrt(Q)**2!=Q
        x=fmpz_poly([0,1])
        B=A
        rows=[]
        for j in range(F.degree()):
            rows.append([-B[j] for j in range(F.degree())])
            B=B*x%F
        J=fmpz_mat(rows).charpoly()
        assert int(J[0])==W and gcd(W,int(J[1]))==1
        for e,(_,_,v) in norms.items():
            if e!=d:
                assert gcd(Q,v)==1
        fs=list(map(int,F.coeffs()))
        cs=list(map(int,A.coeffs()))
        small=[]
        for p in P:
            if Q%p:
                continue
            g=nmod_poly(fs,p).gcd(nmod_poly(cs,p))
            assert g.degree()==1 and p>n
            z=-int(g[0])%p
            r,_=val(Q,p)
            small.append((p,z,r,leg(1-z,p)))
        assert small==([(2328691,179397,1,1)] if d==21 else [])
        print("441: exact cross gcds, scalar-jet gcd, and complete sieve",d,limit,small,flush=True)



if __name__=="__main__":
    if argv[1:] == ["--private-441"]:
        private_441()
        raise SystemExit
    if argv[1:] == ["--angular-obstructions"]:
        actual_angular_obstructions()
        actual_angular_silent_witness()
        raise SystemExit
    tame_controls()
    scalar_character_controls()
    q_unit_character_controls()
    prime_power_full_controls()
    prime_power_forced_above()
    rows=0
    for n in (25,49,441,841,1681,3249,6561,13225,25281):
        for d in range(3,min(n+1,400),2):
            if n%d:
                continue
            M=1<<(n.bit_length()-1)
            if not 6*M<4*n<7*M:
                continue
            dyadic_data(n,d)
            rows+=1
    print("actual dyadic polynomial checks",rows,flush=True)
    for n,d in [(441,21),(3249,57),(13225,115),(25281,159)]:
        j=real_index(n,d)
        s,T=angular_below(n,d)
        print("actual Q3 mixed conductor",n,d,"index",j,"below",s,T,flush=True)
        if j==1 and s==1:
            print("forced above-degree primitive negative angular marker",n,d,flush=True)
