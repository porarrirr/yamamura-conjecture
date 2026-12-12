#!/usr/bin/env python3
"""Exact short p-adic four-branch ledgers in the actual harmonic tower."""
from math import comb, log2, lcm, prod
from argparse import ArgumentParser
from hashlib import sha256
from flint import fmpz_mod_poly_ctx, nmod_poly
from sympy import isprime, primerange


def vr(u,p):
    assert u
    d=0
    while u%p==0:
        u//=p
        d+=1
    return d,u


def power_band(n,p):
    a=int((n.bit_length()-1)/log2(p))
    P=p**a
    while P*p<=n:
        P*=p
        a+=1
    while P>n:
        P//=p
        a-=1
    return a,P,n//P


def chi(u,p):
    u=pow(int(u)%p,(p-1)//2,p)
    assert u in (1,p-1)
    return 1 if u==1 else -1


def periods(q,p):
    # The quadratic-residue exponent half of the primitive q-th roots.
    X=nmod_poly([0,1],p)
    R=nmod_poly([int(j and pow(j,(q-1)//2,q)==1) for j in range(q)],p)
    S=nmod_poly([1]*q,p)
    D=q if q%4==1 else -q
    M=nmod_poly([(1-D)//4,1,1],p)
    roots=sorted((int(x),k) for x,k in M.roots())
    assert len(roots)==2 and all(k==1 for _,k in roots)
    ans=[S.gcd(R-r) for r,k in roots]
    assert all(g.degree()==(q-1)//2 for g in ans)
    assert ans[0]*ans[1]==S
    return ans


def eval_bands(n,p,a,P,k,g):
    """Evaluate p^a F_n(t) mod p^k at the Teichmuller t of g."""
    modulus=p**k
    Ring=fmpz_mod_poly_ctx(modulus)
    F=Ring([int(c) for c in g.coeffs()])
    f=g.degree()
    X=Ring([0,1])%F
    ell=f*((k+f-2)//f)
    t=X.pow_mod(p**ell,F)
    assert t.pow_mod(p**f,F)==t
    def moments(count,z,d):
        # Block (length, geometric power, additive-geometric moments).
        def append(A,B):
            u,x,s=A
            v,y,w=B
            U=[pow(u,j,modulus) for j in range(d+1)]
            sums=[s[j]+x*sum((comb(j,i)*U[j-i]*w[i] for i in range(j+1)),Ring(0))%F
                  for j in range(d+1)]
            return u+v,x*y%F,sums
        A=(0,Ring(1),[Ring(0)]*(d+1))
        B=(1,z,[Ring(1)]+[Ring(0)]*d)
        while count:
            if count&1:
                A=append(A,B)
            count//=2
            if count:
                B=append(B,B)
        return A[2]
    A=Ring(P)
    for j in range(min(a,k-1)+1):
        z=t.pow_mod(p**(a-j),F)
        T=n//(P//p**j)
        b,c=divmod(T,p)
        U=moments(b,z.pow_mod(p,F),k-j-1)
        V=moments(b+1,z.pow_mod(p,F),k-j-1) if c else U
        x=Ring(1)
        for r in range(1,min(T,p-1)+1):
            x=x*z%F
            C=V if r<=c else U
            inv=pow(r,-1,modulus)
            w=sum(((-p)**i*pow(inv,i+1,modulus)*c0 for i,c0 in enumerate(C)),Ring(0))
            A+=p**j*(x*w%F)
    return [int(c) for c in A.coeffs()]


def first_digit(n,p,a,P,g):
    k=2
    while True:
        c=eval_bands(n,p,a,P,k,g)
        if c:
            d=min(vr(x,p)[0] for x in c if x)
            assert d>0
            u=nmod_poly([x//p**d for x in c],p)
            return d,int(g.resultant(u)),tuple(int(x) for x in u.coeffs())
        k*=2


def resultant_quotient(B,G,H,deg_B,p):
    """B is already reduced modulo H*G. G divides the original B."""
    S,r=divmod(B,G)
    assert not r
    D=deg_B-G.degree()
    lc=int(H.leading_coefficient())
    R=int((H*pow(lc,-1,p)).resultant(S))
    ans=R*pow(lc,D,p)*(-1 if (D*H.degree())%2 else 1)%p
    assert ans
    return ans


def local_tower(q,h,p,packets=True):
    assert q!=p and p>2 and isprime(q) and isprime(p)
    n=q**(2*h)
    a,P,b=power_band(n,p)
    X=nmod_poly([0,1],p)
    H=nmod_poly([int(a==0)]+[pow(j,-1,p) for j in range(1,b+1)],p)
    # p accounts for all repeat factors in H*(X-1)*G.
    hp=H.factor()[1]
    period=p*lcm(*(p**f.degree()-1 for f,k in hp if f!=X),p-1)
    m=1+(n-1)%period
    if m<H.degree()+1:
        m+=period
    GG=H.gcd(X.pow_mod(m,H)-1)
    G=GG//(X-1) if int(GG(1))==0 else GG
    O=G*(X-1)
    B=X.pow_mod(m,H*O)-1
    S,r=divmod(B,X-1)
    assert not r
    C=resultant_quotient(S,G,H,n-1,p)
    if packets:
        Pi=periods(q,p)
    rows=[]
    V=0
    U=C
    gamma=1
    trace_disc=1
    for g,k in G.factor()[1]:
        assert k==1
        f=g.degree()
        s=vr(p**f-1,q)[0] if (p**f-1)%q==0 else 0
        order=q**s
        while order>1 and X.pow_mod(order//q,g)==1:
            order//=q
        assert order>1 and X.pow_mod(order,g)==1
        assert n%order==0 and X.pow_mod(order//q,g)!=1
        if packets:
            y=X.pow_mod(order//q,g)
            r=0 if Pi[0].compose_mod(y,g).is_zero() else 1
            assert Pi[r].compose_mod(y,g).is_zero()
        else:
            r=-1
        d,u,digit=first_digit(n,p,a,P,g)
        V+=f*d
        U=U*u%p
        if d%2:
            gamma=gamma*int(g(1))%p
            trace_disc*=(-1)**(f-1)
        rows.append((order,r,tuple(int(c) for c in g.coeffs()),f,d,u,digit))
    ang=1
    rt=0
    for order,r,g,f,d,u,digit in rows:
        if d%2:
            ang=ang*u%p
            rt+=f
    if V%2:
        Hasse=None
    else:
        sign=chi(-1,p)**(rt*(rt-1)//2)*trace_disc*chi(ang,p)
        Hasse=(sign,sign*chi(gamma,p))
    # Discriminant has the extra square factor n, retained in the exact unit.
    return (V,n*U%p,Hasse,rows,C,a,b)


def sector(q,h,p,j,label,eta=None):
    n=q**(2*h)
    assert 1<=j<=2*h
    X=nmod_poly([0,1],p)
    a,P,b=power_band(n,p)
    H=nmod_poly([int(a==0)]+[pow(k,-1,p) for k in range(1,b+1)],p)
    Q=(periods(q,p) if eta is None else eta)[label]
    lev=q**(j-1)
    B=Q.compose_mod(X.pow_mod(lev,H),H)
    G=H.gcd(B)
    M=H*G
    Bp=Q.compose_mod(X.pow_mod(lev,M),M)
    C=resultant_quotient(Bp,G,H,Q.degree()*lev,p)
    depth=0
    U=C
    for g,r in G.factor()[1]:
        assert r==1
        d,u,digit=first_digit(n,p,a,P,g)
        depth+=g.degree()*d
        U=U*u%p
    return depth,U


BANK={
3:{19:(5,10),109:(14,37,74,91),163:(8,16,19,31,70,101,102,108,110,111,152),
   271:(72,212),811:(638,)},
5:{151:(9,),251:(59,103,163,167,222,245),751:(14,99,208,262,378),1051:(371,)},
11:{727:(486,)},13:{677:(649,)}}


def strict_q3(n):
    M=1<<(n.bit_length()-1)
    return 6*M<4*n<7*M


def find(limit=6000):
    """Discovery only: filter phases by floats, recheck exact boundaries."""
    for q,bank in BANK.items():
        ps=list(bank)
        l0=2*log2(q)
        lp={p:l0/log2(p) for p in bank}
        for h in range(8,limit+1):
            y=l0*h
            if not .5849<y%1<.8075:
                continue
            js=[p for p in bank if int(p**((lp[p]*h)%1)) in bank[p]]
            if not js:
                continue
            n=q**(2*h)
            if not strict_q3(n):
                continue
            actual=[]
            for p in js:
                R=local_tower(q,h,p)
                V,u,sign,rows,_,a,b=R
                odds={row[0] for row in rows if row[3]*row[4]%2}
                if len(odds)>=2 and V%2==0 and chi(u,p)==1:
                    # A common odd valuation in >=2 distinct conductors at local square.
                    actual.append((p,V,u,sign,rows,a,b))
            if actual:
                print("fixture",q,h,actual,flush=True)
            if len(actual)>=2:
                break


def direct_sector(q,h,p,j,label):
    # Independent full-degree root product, using one residue field
    # and no H, short quotient, or normalized digit function.
    n=q**(2*h)
    a,P,b=power_band(n,p)
    D=q**j
    d0=D//q
    cyc=nmod_poly([int(i%d0==0) for i in range(D-d0+1)],p)
    g=cyc.factor()[1][0][0]
    f=g.degree()
    k=8
    mod=p**k
    C=fmpz_mod_poly_ctx(mod)
    G=C([int(i) for i in g.coeffs()])
    X=C([0,1])%G
    z=X.pow_mod(p**(f*((k+f-2)//f)),G)
    assert z.pow_mod(D,G)==1 and z.pow_mod(d0,G)!=1
    z0=nmod_poly([int(x)%p for x in z.pow_mod(d0,G).coeffs()],p)
    Q=periods(q,p)[label]
    cs=[P]
    for i in range(1,n+1):
        v,w=vr(i,p)
        cs.append(p**(a-v)*pow(w,-1,mod))
    U=C(1)
    y=C(1)
    count=0
    for i in range(1,D):
        y=y*z%G
        if i%q==0 or Q.compose_mod(z0.pow_mod(i,g),g):
            continue
        count+=1
        A=C(0)
        for c in reversed(cs):
            A=(A*y+c)%G
        U=U*A%G
    assert count==(D-d0)//2 and U.degree()==0 and U
    d,w=vr(int(U[0]),p)
    return d,w%p


def primitive_bits(q,j,p,x,depth):
    D=q**j
    g=1+q
    a=1
    B=0
    for i in range(D//q):
        if depth%2 and chi(1-pow(x,a,p),p)!=chi(1-x,p):
            B|=1<<i
        a=a*g%D
    return B


def project(q,j,B):
    L=q**(j-1)
    s=L//q
    P=sum(1<<(i*s) for i in range(q))
    orig=B
    while B.bit_length()>=P.bit_length():
        B^=P<<(B.bit_length()-P.bit_length())
    def bits(x):
        return [(x>>i)&1 for i in range(x.bit_length())]
    assert nmod_poly(bits(orig),2)%nmod_poly(bits(P),2)==nmod_poly(bits(B),2)
    return B


def split_primes(D,cap):
    # Literal sieve; inclusively no primes omitted in the progression.
    sieve=bytearray(b"\x01")*(cap+1)
    sieve[0:2]=b"\0\0"
    from math import isqrt
    for p in range(2,isqrt(cap)+1):
        if sieve[p]:
            sieve[p*p::p]=b"\0"*((cap-p*p)//p+1)
    return [p for p in range(D+1,cap+1,D) if sieve[p]]


def scan_packet(q,h,j,cap):
    n=q**(2*h)
    D=q**j
    d0=D//q
    R=0
    hits=[]
    ps=split_primes(D,cap)
    for p in ps:
        a,P,b=power_band(n,p)
        assert a>=2 and b<p
        inv=[0,1]
        w=[0]*D
        w[1]=1
        for k in range(2,b+1):
            inv.append((-(p//k)*inv[p%k])%p)
            w[k%D]=(w[k%D]+inv[-1])%p
        X=nmod_poly([0,1],p)
        cyc=nmod_poly([int(i%d0==0) for i in range(D-d0+1)],p)
        G=cyc.gcd(nmod_poly(w,p))
        roots=G.roots()
        assert sum(mult for _,mult in roots)==G.degree() and all(mult==1 for _,mult in roots)
        for x,_ in roots:
            x=int(x)
            v,u,digit=first_digit(n,p,a,P,X-x)
            w0=primitive_bits(q,j,p,x,v)
            R^=w0
            hits.append((p,x,v,u,w0))
    return len(ps),hits,R,project(q,j,R)


def fixtures(cap):
    M=[
       (3,10515,((19,7,(1,1),False),(109,21,(-1,1),True)),(13,1,6)),
       (5,13563,((151,19,(-1,-1),True),(751,451,(1,-1),False)),(7,0,3))]
    for q,h,marks,(w,wv,wu) in M:
        n=q**(2*h)
        assert strict_q3(n)
        overall=[1,1]
        for p,unit,Hasse,same in marks:
            V,u,H,rows,C,a,b=local_tower(q,h,p)
            assert (V,u,H)==(2,unit,Hasse) and chi(u,p)==1
            assert len(rows)==2 and len({r[0] for r in rows})==2 and all(r[3:5]==(1,1) for r in rows)
            assert (rows[0][1]==rows[1][1])==same
            Q=periods(q,p)
            tbl=[]
            for order in sorted({r[0] for r in rows}):
                j=vr(order,q)[0]
                A=[sector(q,h,p,j,label,Q) for label in (0,1)]
                for label,(d,U) in enumerate(A):
                    assert d==sum(r[3]*r[4] for r in rows if r[:2]==(order,label))
                tbl.append((order,A))
            overall=[overall[i]*H[i] for i in (0,1)]
            print("actual",q,h,p,"band",a,b,"second",n//p**(a-1),"local",V,u,H,
                  "quadratic packets",tbl,"contacts",rows,flush=True)
        assert overall==[-1,1]
        R=local_tower(q,h,w,packets=False)
        assert R[:2]==(wv,wu) and (wv%2==1 or chi(wu,w)==-1)
        print("outside witness",w,R[:3],flush=True)
        s=scan_packet(q,h,3,cap)
        print("split census",q,h,cap,s,flush=True)
        if cap==100000:
            assert s==({3:535,5:94}[q],[(109,80,1,20,0x18a)] if q==3 else [(751,693,1,711,0x6dbec0)],
                       {3:0x18a,5:0x6dbec0}[q],{3:0x3c,5:0xea606}[q])
        if cap==1000000:
            assert s==({3:4353,5:783}[q],[(109,80,1,20,0x18a)] if q==3 else [(751,693,1,711,0x6dbec0)],
                       {3:0x18a,5:0x6dbec0}[q],{3:0x3c,5:0xea606}[q])
        assert s[3]!=0
    s=scan_packet(3,10515,2,100000)
    assert s==(1592,[(19,17,1,18,2),(109,27,1,79,2)],0,0)
    print("order-nine zero projection control",s,flush=True)


def top_packet(stride_cap=6890):
    q,j=3,8
    n=q**j
    p0,x0=45205291,25747826
    assert strict_q3(n) and p0==6890*n+1
    found=[]
    count=0
    assert stride_cap in (6890,100000)
    for k in range(2,stride_cap+1,2):
        p=k*n+1
        if not isprime(p):
            continue
        count+=1
        inv=[1,1]
        for i in range(2,n+1):
            inv.append((-(p//i)*inv[p%i])%p)
        H=nmod_poly(inv,p)
        phi=nmod_poly([int(i%(n//q)==0) for i in range(n-n//q+1)],p)
        G=phi.gcd(H)
        if not G.degree():
            continue
        X=nmod_poly([0,1],p)
        assert p==p0 and G==X-x0
        assert pow(x0,n,p)==1 and pow(x0,n//q,p)!=1
        # Independently exclude every lower contact over this p and
        # verify the original harmonic value at precision p^2.
        S=nmod_poly([1]*n,p)
        assert S.gcd(H)==G
        d,u,_=first_digit(n,p,0,1,G)
        assert (d,u)==(1,32715843)
        mod=p*p
        t=pow(x0,p,mod)
        value=0
        for j0 in range(n,0,-1):
            value=(value*t+pow(j0,-1,mod))%mod
        assert (value*t+1)%mod==p*u
        regular=int((S//G).resultant(H))
        assert regular==26043878 and n*u*regular%p==7503335
        proj=project(q,j,primitive_bits(q,j,p,x0,d))
        digest=sha256(proj.to_bytes((proj.bit_length()+7)//8,"big")).hexdigest()
        assert proj.bit_count()==753 and proj.bit_length()==1454
        assert digest=="9e3e838cf7f3f7d5cd5a59a42efe5bfa9c2da3687328edbcf13586f2ce0e8464"
        found.append((p,x0,d,u,digest))
    assert count=={6890:605,100000:7757}[stride_cap] and len(found)==1
    print("top packet split census",n,stride_cap*n+1,count,found,flush=True)


def depth_two_control():
    n=3**90
    p=19
    assert strict_q3(n)
    V,u,H,rows,C,a,b=local_tower(3,45,p)
    assert (V,u,H,a,b)==(3,5,None,33,5)
    assert sorted((r[0],r[4]) for r in rows)==[(3,1),(9,2)]
    mod=p**3
    t=pow(17,p*p,mod)
    assert t!=1 and pow(t,9,mod)==1 and pow(t,3,mod)!=1
    value=0
    for i in range(n//p**(a-2),0,-1):
        e,w=vr(i,p)
        assert e<=2
        value=(value*t + p**(2-e)*pow(w,-1,mod))%mod
    assert value*t%mod==2*p*p
    print("same band, different parity: 3^90 at 19 has depths (1,2)",flush=True)


def dense_controls():
    total=0
    for q,h,ps in [(3,1,(7,13,19,37)),(3,2,(7,13,19,37)),(5,1,(11,19,31,41,59)),
                     (7,1,(11,29,43,71)),(11,1,(23,67)),(13,1,(53,79))]:
        for p in ps:
            D=q if q%4==1 else -q
            assert chi(D,p)==1
            for j,label in [(1,0),(1,1),(2,0),(2,1)]:
                x=sector(q,h,p,j,label)
                y=direct_sector(q,h,p,j,label)
                assert x==y,(q,h,p,j,label,x,y)
                total+=1
    print("literal full root product checks",total)


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--cap",type=int,default=1000000)
    p.add_argument("--skip-top",action="store_true")
    p.add_argument("--top-stride-cap",type=int,default=6890,choices=(6890,100000))
    p.add_argument("--discover",type=int)
    a=p.parse_args()
    if a.discover:
        find(a.discover)
    else:
        fixtures(a.cap)
        dense_controls()
        depth_two_control()
        if not a.skip_top:
            top_packet(a.top_stride_cap)
