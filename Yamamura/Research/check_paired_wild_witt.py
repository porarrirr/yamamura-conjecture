#!/usr/bin/env python3
"""Exact simultaneous ramification and all-depth Witt compression controls."""
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, lcm, prod

from flint import fmpz_mod_poly_ctx, nmod_poly

SEED_R = 11119682142588319881194177366432206922787803033204093513829016402424939859052335
PERIODS = {59: 227985784010710, 131: 16910428693272333051631086641652604545240,
           211: 4635324915321488523170910, 179: 178*179}
PREFIX = {59: (503,81701), 131: (3826,68333), 211: (2966,62247), 179: (2,64222)}
ALL = tuple(PREFIX)
DY = 2**480626
LO = max([3*DY//2]+[m*p**e for p,(m,e) in PREFIX.items()])
HI = min([7*DY//4]+[(m+1)*p**e for p,(m,e) in PREFIX.items()])


def chi(a,p):
    u=pow(int(a)%p,(p-1)//2,p)
    assert u in (1,p-1)
    return 1 if u==1 else -1


def crt(a,m,b,n):
    assert gcd(m,n)==1
    return a+m*((b-a)*pow(m,-1,n)%n),m*n


def degree(h):
    # Congruence on the whole degree away from marked p, and on the
    # p-free degree at each p. No modular order of a large h is imposed.
    B=prod(p**e for p,e in zip(ALL,h))
    T=lcm(2,*(r//p for p,r in PERIODS.items()))
    assert gcd(T,prod(ALL))==1
    t,M=SEED_R*pow(B,-1,T)%T,T
    for p,e in zip(ALL,h):
        a=SEED_R*pow(B//p**e,-1,p)%p
        assert a
        t,M=crt(t,M,a,p)
    z=isqrt(LO)//B+1
    z+=(t-z)%M
    s=B*z
    n=s*s
    assert LO<n<HI and s%2 and n.bit_length()==480627
    for p,e in zip(ALL,h):
        assert gcd(n//p**(2*e),p)==1
    return n


def row(n,p,h):
    v=2*h
    m=n//p**v
    k,a0=PREFIX[p]
    if p==179:
        # Only the first band is needed at the separate angular witness.
        a0-=1
        k=n//p**a0
        assert k//p==2
    assert n//p**a0==k and a0>=v+2
    a=a0+1
    b=k//p
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    X=nmod_poly([0,1],p)
    B=PERIODS[p]
    m0=1+(m-1)%B
    G=H.gcd(X.pow_mod(m0,H)-1)
    assert int(H(1)) and int(G(1))
    O=(X-1)*G
    J=H*O
    assert X.pow_mod(B,J//X)==1
    Q,R=divmod(X.pow_mod(m0,J)-1,O)
    assert not R
    C=int(H.resultant(Q))*pow(int(H.leading_coefficient()),
                               (m-1-G.degree()-Q.degree())%(p-1),p)%p
    C=C*(-1)**((m-1-G.degree())*b)%p
    assert C
    sing=marker=disc=1
    contacts=[]
    blocks=[[],[]]
    for g,e in G.factor()[1]:
        assert e==1
        P=fmpz_mod_poly_ctx(p*p)
        gp=P([int(c) for c in g.coeffs()])
        x=P([0,1])
        f=g.degree()
        z=x.pow_mod(p**f,gp)
        y=z.pow_mod(p**(a0%f),gp)
        assert z.pow_mod(p**f,gp)==z
        out=P(0)
        for j in range(k,0,-1):
            c=pow(j//p,-1,p*p) if j%p==0 else p*pow(j,-1,p*p)
            out=(out*y+c)%gp
        out=out*y%gp
        cs=[int(w) for w in out.coeffs()]
        assert cs and all(w%p==0 for w in cs)
        V=nmod_poly([w//p for w in cs],p)
        sing=sing*int(g.resultant(V))%p
        marker=marker*int(g(1))%p
        contacts.append((f,tuple(V.coeffs())))
        disc*=(-1)**(f-1)
        for i in range(2):
            blocks[i].append((f,1,chi(int(g.resultant(V)),p)*chi(int(g(1)),p)**i))
        # For these split banks, verify exact orders and conductor layers.
        if p in (131,211):
            x0=-int(g[0])%p
            cand={131:{58:5,9:65},211:{188:5,36:105}}[p][x0]
            assert m%cand==0 and pow(x0,cand,p)==1
            assert all(pow(x0,j,p)!=1 for j in range(1,cand))
    r=G.degree()
    # All contacts are depth one; all other tame centers are units.
    # Whole wild stacks are hyperbolic, not dropped one layer at a time.
    val=v-a*(n-1)+p**v*r
    unit=m*C*sing%p
    if p==179:
        assert (pow(2,m%(p-1),p)+1)*pow(3,-1,p)%p==159
        assert C==159*pow(pow(2,(m-1)%(p-1),p),-1,p)%p
    first=chi(-1,p)**(r*(r-1)//2)*disc*chi(sing,p)
    second=first*chi(marker,p)
    rank=n-(m-r)
    U=trace_invariants(p,rank,disc*chi(C,p),blocks[0])
    V=trace_invariants(p,rank,disc*chi(C*int(G(1)),p),blocks[1])
    assert U==(val%2,chi(unit,p),first) and V==(val%2,chi(unit,p),second)
    return (r,val%2,C,sing,unit,first,second,contacts)


def weighted_exponent(p,a,v,d,r,identity=False):
    ell=max(0,min(v,(a+v+2-identity-d)//2))
    def weighted_sum(j):
        return (1-(j+1)*p**j+j*p**(j+1))//(p-1)**2
    S0=(p**v-p**ell)//(p-1)
    S1=weighted_sum(v)-weighted_sum(ell)
    exponent=(p**ell-identity)*d+((p-1)*(a+v+2-identity)+r)*S0-2*(p-1)*S1
    return ell,exponent


def compact_lines(beta,d,ell,c,u,mark,W,identity,angle,tw):
    # Each line is (p-valuation parity, quadratic residue sign over K).
    if identity:
        if not ell%2:
            return []
        if tw==0:
            return [(1-d,u),(d,beta*u)]
        v=c*beta**(W+1)
        return [(0,v),(1,beta*v)]
    compact=[((d+ell)%2,u*mark**tw)]
    if angle==2 and ell%2:
        v=c*beta**W*mark**tw
        compact.extend([(0,v),(1,beta*v)])
    return compact


def trace_invariants(p,rank,regular_det,blocks):
    """Determinant parity/unit and Hasse of compressed Qp trace + padding.

    blocks: (unramified degree, p-parity, residue-field coefficient sign).
    regular_det: character of the full complementary unit determinant.
    """
    beta=chi(-1,p)
    s0,s1,r,used=regular_det,1,0,0
    for f,e,u in blocks:
        gamma=(-1)**(f-1)*u
        used+=f
        if e:
            r+=f
            s1*=gamma
        else:
            s0*=gamma
    # rank here excludes the unchanged regular unit block.
    assert rank>=used and (rank-used)%2==0
    s0*=beta**(((rank-used)//2)%2)
    return r%2,s0*s1,beta**(r*(r-1)//2)*s1**(r+1)*s0**r


def exponent_test():
    total=0
    for p,v,extra,r,ide in product((3,5,11),(0,2,4,18),(0,4,15),(1,2,3),(0,1)):
        a=v+extra
        for d in range(a+v+5):
            Ws=[a+v+2-ide-2*j for j in range(1,v+1)]
            ds=[(p-1)*p**j*min(d,W)+(p**j*r if d>W else 0) for j,W in enumerate(Ws)]
            assert weighted_exponent(p,a,v,d,r,ide)==(sum(d<=W for W in Ws),(1-ide)*d+sum(ds))
            total+=1
    print("exact original-layer vs summed exponents",total)


def invariants(Q,beta):
    r=sum(e for e,c in Q)
    u=prod(c for e,c in Q)
    h=beta**(r*(r-1)//2)*prod(c for e,c in Q if e)**(r+1)*prod(c for e,c in Q if not e)**r
    return r%2,u,h


def hp(beta,k):
    return [(0,1),(0,beta)]*k


def stack_test():
    total=0
    for p,f,t in product((3,5,7,11),(1,2,3),(2,4,6,8)):
        q=p**f
        beta=(-1)**((q-1)//2)
        for ell,d,W,c,u,mark,identity,angle,tw in product(
                range(t+1),range(2),range(2),(-1,1),(-1,1),(-1,1),(0,1),(1,2,3),(0,1)):
            if identity and (angle!=1 or f!=1 or mark!=1):
                continue
            if angle==2 and f==1:
                continue
            original=[] if identity else [(d,u*mark**tw)]
            compact=compact_lines(beta,d,ell,c,u,mark,W,identity,angle,tw)
            planes=0
            for j in range(1,t+1):
                E=(p-1)*p**(j-1)
                if j<=ell:
                    odd=identity*tw
                    c_j=beta**(j+d)*(u*mark**tw)
                else:
                    odd=(angle+identity*tw)%2
                    c_j=beta**(j+W+identity*tw)*c*mark**tw
                planes+=(E-(0 if odd else 2))//2
                if not odd:
                    original.extend([(0,c_j),(1,beta*c_j)])
            dim=len(original)+2*planes
            assert dim>=len(compact) and (dim-len(compact))%2==0
            assert invariants(original+hp(beta,planes%2),beta)==invariants(
                compact+hp(beta,((dim-len(compact))//2)%2),beta)
            total+=1
    print("exact finite odd-place Witt controls",total)


def vp(a,p):
    assert a
    e=0
    while a%p==0:
        a//=p
        e+=1
    return e,a


def ramified_mismatch_test():
    # Same Hasse flip for both weights; the determinant is unchanged.
    cases=0
    for p,f,d,u,c,mark in product((3,5,7,11),range(2,9),range(2),(-1,1),(-1,1),(-1,1)):
        beta=chi(-1,p)
        rho=beta**f
        old=trace_invariants(p,f*p*p,1,[(f,d,u*mark)])
        new=trace_invariants(p,f*p*p,1,[(f,1-d,u*mark),(f,0,c*mark),(f,1,rho*c*mark)])
        assert old[:2]==new[:2] and old[2]*new[2]==rho**d*u*c
        cases+=1
    print("quadratic angular anomaly, both twists",cases)


def direct_gram(n,p,a,precision,twist):
    mod=p**precision
    w=[p**a]+[p**(a-vp(j,p)[0])*pow(vp(j,p)[1],-1,mod)
              for j in range(1,n)]
    w[0]+=p**(a-vp(n,p)[0])*pow(vp(n,p)[1],-1,mod)
    S=sum(w)
    T=[(n*w[-k%n]-S)%mod for k in range(n)]
    if twist:
        T=[(T[j]-T[(j+1)%n])%mod for j in range(n)]
    Q=[[T[(i+j)%n] for j in range(n-1)] for i in range(n-1)]
    return modular_diagonal(Q,p,mod,precision)


def modular_diagonal(Q,p,mod,precision):
    R=[]
    val=0
    size=len(Q)
    for k in range(size):
        best=precision
        pivot=None
        for i in range(k,size):
            for j in range(i,size):
                x=Q[i][j]
                if x:
                    d=vp(x,p)[0]
                    if d<best:
                        best=d
                        pivot=(i,j)
                        if best==0:
                            break
            if best==0:
                break
        assert pivot is not None
        i,j=pivot
        if i!=j and (not Q[i][i] or vp(Q[i][i],p)[0]>best):
            if Q[j][j] and vp(Q[j][j],p)[0]==best:
                i=j
            else:
                Q[i][i]=(Q[i][i]+2*Q[i][j]+Q[j][j])%mod
                for l in range(k,size):
                    if l!=i:
                        Q[i][l]=Q[l][i]=(Q[i][l]+Q[j][l])%mod
        Q[i],Q[k]=Q[k],Q[i]
        for l in range(k,size):
            Q[l][i],Q[l][k]=Q[l][k],Q[l][i]
        d,u=vp(Q[k][k],p)
        assert d==best
        val+=d
        R.append((d%2,chi(u,p)))
        div=p**d
        z=pow(u,-1,mod)
        for i in range(k+1,size):
            assert Q[k][i]%div==0
            fac=Q[k][i]//div*z%mod
            for j in range(i,size):
                Q[j][i]=Q[i][j]=(Q[i][j]-fac*Q[k][j])%mod
    return val,invariants(R,chi(-1,p))


def direct_small_profile(n,p):
    v,m=vp(n,p)
    P,a=1,0
    while P*p<=n:
        P*=p
        a+=1
    b=n//P
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    S=nmod_poly([1]*m,p)
    G=S.gcd(H)
    C=int((S//G).resultant(H))
    assert C
    branches=[(g,False) for g,e in G.factor()[1] if e==1]
    if v:
        branches.append((X-1,True))
    unit=chi(C,p)
    ell_sum,blocks=0,[[],[]]
    for g,ide in branches:
        f=g.degree()
        prec=16
        mod=p**prec
        ctx=fmpz_mod_poly_ctx(mod)
        pol=ctx([int(x) for x in g.coeffs()])
        x=ctx([0,1])
        y=x.pow_mod(p**(f*((prec+f-2)//f)),pol)
        A=ctx(0)
        for j in range(n,0,-1):
            e,z=vp(j,p)
            A=(A*y+p**(a-e)*pow(z,-1,mod))%pol
        A=(A*y+P)%pol
        coeff=[int(x) for x in A.coeffs()]
        assert coeff
        d=min(vp(x,p)[0] for x in coeff if x)
        u=chi(int(g.resultant(nmod_poly([x//p**d for x in coeff],p))),p)
        r=1
        c=chi(-m,p)**f
        mark=1 if ide else chi(int(g(1)),p)
        if not ide:
            Hp=nmod_poly([0]+[pow(j,-1,p) for j in range(1,p)],p)
            if not Hp%g:
                r=3 if f==1 else 2
                if r==2:
                    z=X.pow_mod(p,g)
                    num=(-m*(z-X))%g
                    den=(2*(X-1)*(z-1))%g
                    c=chi(int(g.resultant(num))*int(g.resultant(den)),p)
        ell,E=weighted_exponent(p,a,v,d,r,ide)
        ell_sum+=f*E
        if not ide:
            unit*=(-1)**(f-1)
        for tw in range(2):
            blocks[tw].extend((f,e,U) for e,U in compact_lines(
                chi(-1,p)**f,d%2,ell,c,u,mark,(a-ide)%2,ide,r,tw))
    for tw in range(2):
        expected=trace_invariants(p,n-m+G.degree(),unit*chi(int(G(1)),p)**tw,blocks[tw])
        V,inv=direct_gram(n,p,a,40,tw)
        assert V==v*(n-2+tw)+ell_sum and inv==expected,(n,p,tw,V,inv,expected)
    return G.degree()


def direct_wild_split(n,p,y0,a,v):
    # Whole split orbit Gram over Qp, independently from cyclic moments.
    # Identity omits T=1, so subtract the identity trace for each monomial.
    precision=40
    mod=p**precision
    y=pow(y0,p**(precision-1),mod)
    t=p**v
    w=[p**a]+[0]*(t-1)
    q=1
    for j in range(1,n+1):
        q=q*y%mod
        e,u=vp(j,p)
        w[j%t]=(w[j%t]+q*p**(a-e)*pow(u,-1,mod))%mod
    center=sum(w)%mod
    d,u=vp(center,p)
    ide=y0==1
    Hp=sum(pow(y0,j,p)*pow(j,-1,p) for j in range(1,p))%p
    r=1 if ide or Hp else 3
    ell,E=weighted_exponent(p,a,v,d,r,ide)
    for tw in (0,1):
        wt=[(w[j]-y*w[(j-1)%t])%mod for j in range(t)] if tw else w
        R=sum(wt)
        moments=[(t*wt[-j%t]-ide*R)%mod for j in range(t)]
        Q=[[moments[(i+j)%t] for j in range(t-ide)] for i in range(t-ide)]
        blocks=[(1,e,c) for e,c in compact_lines(
            chi(-1,p),d%2,ell,chi(-(n//t),p),chi(u,p),1 if ide else chi(1-y0,p),
            (a-ide)%2,ide,r,tw)]
        val,inv=modular_diagonal(Q,p,mod,precision)
        assert inv==trace_invariants(p,t-ide,1,blocks)
        assert val==E+v*(t-2*ide+ide*tw)
    return d,ell


def dense_checks():
    cases=[(9,3),(25,5),(49,7),(81,3),(81,5),(225,3),(225,5),
           (25,11),(225,31),(225,61),(225,71),(121,11),(121,7),(441,3),(441,7)]
    print("literal full weighted Gram pairs",len(cases),
          "tame contact degree sum",sum(direct_small_profile(n,p) for n,p in cases))
    assert direct_wild_split(3025,11,9,3,2)==(1,2)
    assert direct_wild_split(847,11,1,2,2)==(4,0)
    print("literal wild orbit Gram pairs: actual split scalar and deep identity")


def extra_degree_prime_certificate():
    T=lcm(2,*(r//p for p,r in PERIODS.items()))
    D0=gcd(T,SEED_R)
    assert D0==3*5*7*13*29
    D=D0*59*131*211
    T//=D0
    assert gcd(SEED_R//D0,T)==gcd(D//D0,T)==1
    z=(SEED_R//D0)*pow(D//D0,-1,T)%T
    for p in ALL:
        u=SEED_R*pow(D//p if D%p==0 else D,-1,p)%p
        z,T=crt(z,T,u,p)
    ell=1049
    assert gcd(z,T)==1 and T%ell!=0
    assert all(ell%j for j in range(2,isqrt(ell)+1))
    m=D*D
    assert m==4167473277488773113225 and 2*ell**7<=m<3*ell**7
    assert m%131==0 and pow(-2,131,ell)==1
    P=ell*ell
    y=pow(-2,ell,P)
    q=m//ell**6
    # Literal normalized original constant-zero sum at the only contact.
    c=sum((pow(j//ell,-1,P) if j%ell==0 else ell*pow(j,-1,P))*pow(y,j,P)
          for j in range(1,q+1))%P
    assert c==ell*806
    print("independent quadratic character",ell,"depth-one constant-zero contact",c//ell)


def main():
    assert pow(9,13,131)==58 and pow(36,21,211)==pow(188,3,211)
    assert pow(3,2,5)==4
    for h in ((0,0,0,0),(1,2,3,0),(73,125,211,4)):
        n=degree(h)
        rows=[row(n,p,e) for p,e in zip(ALL,h)]
        assert [R[:7] for R in rows[:3]]==[
            (2,0,40,34,29,-1,1),
            (2,0,94,61,77,-1,-1),
            (2,0,143,105,65,-1,-1)]
        assert rows[3][:5]==(0,0,30,1,176)
        assert chi(rows[3][4],179)==-1
        for p,e,opposite in zip((131,211),h[1:3],(False,True)):
            D=p**(2*e)
            x,y=D,(-D if opposite else D)
            assert (x%2,y%2)==(1,1)
            assert ((x+y)%4,(y-x)%4)==((0,2) if opposite else (2,0))
        for p,R,j in zip(ALL,rows,range(4)):
            print("wild height",2*h[j],"prime",p,"exact",R)
        H=sha256(n.to_bytes((n.bit_length()+7)//8,'big')).hexdigest()
        print("degree digest",H)
    stack_test()
    exponent_test()
    ramified_mismatch_test()
    extra_degree_prime_certificate()
    dense_checks()


if __name__=="__main__":
    main()
