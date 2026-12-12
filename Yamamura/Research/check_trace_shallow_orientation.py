"""Tame harmonic depth and Hasse signs from unramified trace coordinates."""
from argparse import ArgumentParser
from hashlib import sha256
from math import comb, isqrt, lcm
from pathlib import Path
from runpy import run_path

from flint import fmpz_mod_poly_ctx, nmod_poly
from sympy import isprime

RAMIFIED_SHA = "1f316f4a38f399338a3e56f3900b1706c52a19fcaa819632ade51f8c5aea425b"


def power_data(n, p):
    P = 1
    while P*p <= n:
        P *= p
    return P


def cheb_pair(k, Y, F):
    """(U_k,U_{k+1}) with U_0=0,U_1=1 and U_{j+1}=YU_j-U_{j-1}."""
    one = Y**0
    a,b = one-one,one
    for bit in bin(k)[2:]:
        c = (a*(2*b-Y*a)) % F
        d = (b*b-a*a) % F
        a,b = (d,(Y*d-c)%F) if bit == "1" else (c,d)
    return a,b


def real_dirichlet(n, Y, F):
    a,b = cheb_pair((n-1)//2,Y,F)
    return (a+b)%F


def decompose(cs, Y):
    """S=A(z)+A(z^-1) and U=(A(z)-A(z^-1))/(z-z^-1)."""
    one = Y**0
    a,b = one-one,one-one
    for c in reversed(cs):
        a,b = c*one-b,a+Y*b
    return 2*a+Y*b,b


def leading_pairs(n,p,P):
    Y = nmod_poly([0,1],p)
    S,U = decompose([int(P==1)]+[pow(j,-1,p) for j in range(1,n//P+1)],Y)
    N = (S*S-(Y*Y-4)*U*U)*pow(4,-1,p)
    assert N
    h = (n-1)//2
    if N.degree()==0:
        return Y**0,pow(int(N[0]),h,p)
    c = N.gcd(real_dirichlet(n,Y,N))
    q,r = divmod(real_dirichlet(n,Y,N*c),c)
    assert not r
    degree = h-c.degree()
    lead = int(N.leading_coefficient())
    res = (N*pow(lead,-1,p)).resultant(q)
    reg = int(res)*pow(lead,degree,p)*(-1)**((degree*N.degree())%2) % p
    assert reg
    return c,reg


def trace_value_bands(n,p,P,prec,y,F,R):
    """Modular normalized harmonic coefficients, grouped by p-adic depth."""
    m=p**prec
    Z=(R(0),R(0))
    O=(R(1),R(0))
    X=(R(0),R(1))
    def add(A,B):
        return ((A[0]+B[0])%F,(A[1]+B[1])%F)
    def scale(c,A):
        return (c*A[0]%F,c*A[1]%F)
    def mul(A,B):
        a,b=A
        c,d=B
        bd=b*d%F
        return ((a*c-bd)%F,(a*d+b*c+y*bd)%F)
    def power(A,k):
        B=O
        while k:
            if k&1:
                B=mul(B,A)
            k//=2
            if k:
                A=mul(A,A)
        return B
    total=scale(P,O)
    power_p=P
    for j in range(prec):
        if power_p==0:
            break
        top=n//power_p
        t=prec-1-j
        z=power(X,power_p)
        w=power(z,p)
        def moments(count):
            def append(A,B):
                h,u,s=A
                k,v,b=B
                sums=[]
                for ell in range(t+1):
                    wj=Z
                    for i in range(ell+1):
                        wj=add(wj,scale(comb(ell,i)*pow(h,ell-i,m)%m,b[i]))
                    sums.append(add(s[ell],mul(u,wj)))
                return h+k,mul(u,v),sums
            A=(0,O,[Z]*(t+1))
            B=(1,w,[O]+[Z]*t)
            while count:
                if count&1:
                    A=append(A,B)
                count//=2
                if count:
                    B=append(B,B)
            return A[2]
        q,r=divmod(top,p)
        lo=moments(q)
        hi=moments(q+1) if r else lo
        a=O
        for i in range(1,min(top,p-1)+1):
            a=mul(a,z)
            v=Z
            for ell,b in enumerate(hi if i<=r else lo):
                v=add(v,scale((-p)**ell*pow(i,-ell-1,m)%m,b))
            total=add(total,scale(p**j,mul(a,v)))
        power_p//=p
    return total


def lifted_coordinates(n,p,P,g,prec,*,compare=False):
    """Evaluate in the trace orbit alone; do not split z²-yz+1."""
    m = p**prec
    R = fmpz_mod_poly_ctx(m)
    F = R([int(x) for x in g])
    X = R([0,1])
    Y0 = nmod_poly([0,1],p)
    der = real_dirichlet(n,Y0,g*g).derivative() % g
    c,u,_ = der.xgcd(g)
    assert c == 1
    u = R([int(x) for x in u]) % F
    y = X % F
    for _ in range(prec-1):
        y = (y-u*real_dirichlet(n,y,F)) % F
    assert real_dirichlet(n,y,F).is_zero()
    a,b=trace_value_bands(n,p,P,prec,y,F,R)
    if compare:
        c,d=R(0),R(0)
        for j in range(n,0,-1):
            k,v=j,P
            while k%p==0:
                k//=p
                v//=p
            c,d=(R(v*pow(k,-1,m))-d)%F,(c+y*d)%F
        c,d=(R(P)-d)%F,(c+y*d)%F
        assert (a,b)==(c,d)
    S,U=(2*a+y*b)%F,b
    N = (a*a+y*a*b+b*b) % F
    return y,S,U,N


def coeff_depth(w,p):
    assert w
    d = 10**9
    for c in w:
        a=int(c)
        if a:
            v=0
            while a%p==0:
                a//=p
                v+=1
            d=min(d,v)
    return d


def reduction(w,p,d=0):
    return nmod_poly([int(c)//p**d for c in w],p)


def char(u,p):
    t=pow(int(u)%p,(p-1)//2,p)
    assert t in (1,p-1)
    return 1 if t==1 else -1


def trace_orbit(n,p,P,g):
    Y = nmod_poly([0,1],p)
    for prec in (2,3,4,6,9,14,20):
        y,S,U,N = lifted_coordinates(n,p,P,g,prec,compare=n<=500)
        if N:
            break
    else:
        raise ValueError("increase precision: no pair norm digit")
    total=coeff_depth(N,p)
    shallow=min(coeff_depth(V,p) for V in (S,U) if V)
    deep=total-shallow
    assert total>0 and 0<=shallow<=deep
    nu=reduction(N,p,total)
    s=reduction(S,p,shallow)
    u=reduction(U,p,shallow)
    split = char(g.resultant(Y*Y-4),p)==1
    f=g.degree()
    if shallow != deep:
        assert split and s and u and (s*s-(Y*Y-4)*u*u)%g==0
    def norm(x):
        return int(g.resultant(x))
    full=norm(nu)
    k,l=shallow%2,deep%2
    if k==l==1:
        odd_unit=full
        marker=char(norm(2-Y),p)
        odd_count,cycles=2*f,2 if split else 1
    elif k!=l:
        odd_unit=norm(s) if k else full*pow(norm(s),-1,p)%p
        a,b=cheb_pair((n+1)//2,Y,g)
        theta=(2*b-Y*a)%g
        marker=char(norm(((-1)**k*s*u*theta)%g),p)
        odd_count,cycles=f,1
    else:
        odd_unit,marker,odd_count,cycles=1,1,0,0
    return shallow,deep,full,odd_unit,marker,odd_count,cycles,split


def trace_profile(n,p):
    """Squareclass/Hasse interpretation stated for odd square n."""
    assert n%2 and p>2 and n%p and isprime(p)
    P=power_data(n,p)
    c,unit=leading_pairs(n,p,P)
    valuation=r=cycles=0
    angular=marker=1
    qa=qb=nmod_poly([1],p)
    rows=[]
    for g,k in c.factor()[1]:
        assert k==1
        d,e,v,u,w,b,l,split=trace_orbit(n,p,P,g)
        rows.append((tuple(int(x) for x in g),d,e,u,w,split))
        valuation+=(d+e)*g.degree()
        unit=unit*v%p
        r+=b
        cycles+=l
        if d%2!=e%2:
            qa*=g
        elif d%2:
            qb*=g
        angular=angular*u%p
        marker*=w
    Y=nmod_poly([0,1],p)
    f=qa.degree()
    ds=int(qa.resultant(qa.derivative()))*(-1)**(f*(f-1)//2) if f else 1
    discr=char(ds*int(qb.resultant(Y*Y-4)),p)
    assert discr==(-1)**(r-cycles)
    ha=char((-1)**(r*(r-1)//2)*pow(unit,r,p)*angular,p)*discr
    return valuation%2==0 and char(unit,p)==1, (ha,ha*marker), valuation, unit, rows


def synthetic_orientation():
    trials=0
    for p in (7,11,13,19,23,31):
        oddpart=p-1
        while not oddpart%2:
            oddpart//=2
        M=p**6
        for z0 in range(2,p):
            if pow(z0,oddpart,p)!=1:
                continue
            z=pow(z0,p**5,M)
            w=pow(z,-1,M)
            h=pow(z0,(oddpart+1)//2,p)
            theta=(h+pow(h,-1,p))%p
            for k in range(4):
                for ell in range(4):
                    if k%2==ell%2:
                        continue
                    for a,b in ((1,2),(2,1),(3,4),(4,3)):
                        A,B=a*p**k,b*p**ell
                        d=min(k,ell)
                        S=(A+B)//p**d
                        U=((A-B)*pow(z-w,-1,M)%M)//p**d
                        actual=char(1-(z if k%2 else w),p)
                        assert actual==char((-1)**d*S*U*theta,p)
                        trials+=1
    print("synthetic shallow marker checks",trials,flush=True)


def phase_digits(n,p,k):
    P=power_data(n,p)
    assert P>=p**k
    return tuple(n//(P//p**i)%p for i in range(k))


def split_rows(n,p,prec,z):
    """Independent direct scalar rows, no trace coordinates or moments."""
    M=p**prec
    P=power_data(n,p)
    x=pow(z,p**(prec-1),M)
    assert pow(x,n,M)==1
    val=P
    for j in range(prec):
        q=P//p**j
        assert q
        w=pow(x,q,M)
        r=1
        acc=0
        for i in range(1,n//q+1):
            r=r*w%M
            if i%p:
                acc=(acc+r*pow(i,-1,M))%M
        val+=p**j*acc
    return val%M


def selected_actual(check):
    cases=[
        # Noncontact witness for each here is p=7 (see below).
        (1818615,19,(11,9),(3,9),(1,3),(4,2),(4,11,(1,1))),
        (980876310381,109,(27,80),(9,27),(3,1),(17,61),(4,61,(-1,1))),
    ]
    for s,p,roots,orders,depths,digits,expected in cases:
        n=s*s
        H=1<<(n.bit_length()-1)
        assert 6*H<4*n<7*H and n%p
        P=power_data(n,p)
        # Full exact stationary set in the root coordinate, not merely
        # the selected roots. They are the two distinct conductors.
        X=nmod_poly([0,1],p)
        A=nmod_poly([0]+[pow(i,-1,p) for i in range(1,n//P+1)],p)
        assert A.gcd(X.pow_mod(n,A)-1)==(X-roots[0])*(X-roots[1])
        for r,o in zip(roots,orders):
            assert next(i for i in range(1,p) if pow(r,i,p)==1)==o
        prof=trace_profile(n,p)
        assert prof[:4]==(True,expected[2],expected[0],expected[1])
        for r,d,u in zip(roots,depths,digits):
            y=(r+pow(r,-1,p))%p
            g=nmod_poly([-y,1],p)
            row=trace_orbit(n,p,P,g)
            assert row[:2]==(0,d) and row[3]==u
            if p==19:  # small direct independent all-band sums
                assert split_rows(n,p,d+1,r)==p**d*u
        other=trace_profile(n,7)
        assert other[:3]==(False,(1,1),0) and other[4]==[]
        if check and p==109:
            direct=check(n,p)
            assert direct[:4]==prof[:4]
        phase=phase_digits(n,p,4)
        print("actual distinct conductors",s,n,p,phase,orders,depths,digits,
              prof[:4],"external p=7 unit",other[3],flush=True)


def run(check):
    for n,p in [(231**2,43),(237**2,1423),(115**2,11),(3579**2,19),
                (25,31),(49,19),(9,7),(17,47),(319**2,59),(945993**2,103),
                (988904667**2,103),(57,11),(105,13)]:
        r=trace_profile(n,p)
        if check and (d:=check(n,p)):
            assert r[:4]==d[:4],(n,p,r,d)
        print(n,p,r,flush=True)


def move_external_witness():
    """Retain the p=109 collision exactly, but make p=7 band one."""
    p=109
    s0=980876310381
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,38)],p)
    Q=H*(X-1)*(X-27)*(X-80)
    factors=Q.factor()[1]
    assert sorted((g.degree(),m) for g,m in factors)==[(1,1),(1,1),(1,2),(1,2),(34,1)]
    period=2*lcm(2*(p-1),p,*(p**g.degree()-1 for g,_ in factors if g!=X))
    assert period.bit_length()==238
    prefix=37*p**3+31*p*p+10*p+1
    for e in range(11,100):
        lo=prefix*p**(e-3)
        hi=(prefix+1)*p**(e-3)-1
        P7=power_data(lo,7)
        for k in range(lo.bit_length()-1,hi.bit_length()):
            bit=1<<k
            for B in (P7,7*P7):
                a,b=max(lo,6*bit//4+1,B),min(hi,7*bit//4-1,2*B-1)
                if a>b:
                    continue
                s=isqrt(a-1)+1
                s+=(s0-s)%period
                if s*s>b:
                    continue
                n=s*s
                assert e==93 and s%2 and n%p and n%7 and n%13
                assert phase_digits(n,p,4)==(37,31,10,1)
                assert trace_profile(n,p)[:4]==(True,(-1,1),4,61)
                assert trace_profile(n,7)==(True,(1,1),0,1,[])
                assert trace_profile(n,5)==(True,(1,1),0,1,[])
                r=trace_profile(n,13)
                assert r[:4]==(False,(1,-1),1,5)
                z=nmod_poly([0,1],13)
                b13=n//power_data(n,13)
                h=nmod_poly([0]+[pow(i,-1,13) for i in range(1,b13+1)],13)
                cf=h.gcd(z.pow_mod(n,h)-1)
                roots=[int(a) for a,_ in cf.roots() if a!=1]
                assert len(roots)==1 and split_rows(n,13,2,roots[0])==13*8
                print("moved external witness", e, "root",s, "p=13 root",roots[0],
                      "depth/unit",r[2:4],flush=True)
                return
    raise AssertionError("no exact CRT/phase intersection")


def quiet_panel():
    # Same exact phase prescription as above, now at e=300. Intersect
    # the band-one intervals for five smaller primes before CRT rounding.
    p=109
    s0=980876310381
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,38)],p)
    factors=(H*(X-1)*(X-27)*(X-80)).factor()[1]
    L=2*lcm(2*(p-1),p,*(p**g.degree()-1 for g,_ in factors if g!=X))
    prefix=37*p**3+31*p*p+10*p+1
    a=prefix*p**297
    b=(prefix+1)*p**297-1
    D=1<<(a.bit_length()-1)
    a,b=max(a,6*D//4+1),min(b,7*D//4-1)
    panel=(7,13,17,19,23)
    for q in panel:
        B=power_data(a,q)
        a,b=max(a,B),min(b,2*B-1)
    s=isqrt(a-1)+1
    s+=(s0-s)%L
    if any(s%q==0 for q in panel):
        s+=L
    n=s*s
    assert a<=n<=b and s%2 and s.bit_length()==1018
    assert phase_digits(n,109,4)==(37,31,10,1)
    assert trace_profile(n,109)[:4]==(True,(-1,1),4,61)
    for q in (5,7,13,17,19,23,29):
        assert n%q and trace_profile(n,q)==(True,(1,1),0,1,[])
    # Ramified p=3,11: no tame contacts, including identity. The wild
    # fibres give H(z)^(p^(e+a)) on nonidentity tame roots and contribute
    # H(1)^(p^e*(p^a-1))=1 at the identity. It remains to check the
    # *unit* tame resultant; no wild evaluation or Hensel lift is needed.
    for q,b0 in ((3,1),(11,2)):
        m=n
        while m%q==0:
            m//=q
        bq=n//power_data(n,q)
        assert m<n and bq==b0
        Y=nmod_poly([0,1],q)
        h=nmod_poly([0]+[pow(i,-1,q) for i in range(1,bq+1)],q)
        assert h.gcd(Y.pow_mod(m,h)-1)==1
        if bq==2:
            assert q!=3
            norm=pow(2,-(m-1),q)*(pow(-2,m,q)-1)*pow(-3,-1,q)%q
            assert norm==1
        # For H=X the resultant is one since m is odd.
    assert trace_profile(n,31)==(False,(1,1),0,3,[])
    print("quiet panel e=300, root bits",s.bit_length(),
          "all odd p<31 squares; p=31 unit 3; retained p=109",flush=True)


if __name__=="__main__":
    a=ArgumentParser(__doc__)
    a.add_argument("--direct",type=Path)
    opts=a.parse_args()
    ref=None
    if opts.direct:
        assert sha256(opts.direct.read_bytes()).hexdigest()==RAMIFIED_SHA
        ref=run_path(str(opts.direct))["collision"]
    synthetic_orientation()
    run(ref)
    selected_actual(ref)
    move_external_witness()
    quiet_panel()
