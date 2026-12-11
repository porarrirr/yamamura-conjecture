"""Complete local squareclass at 17 and 97 for odd-square degrees (Python/FLINT)."""

import argparse
from functools import lru_cache
from math import comb, isqrt, lcm, prod
from resource import RUSAGE_SELF, getrusage
from time import monotonic

from flint import fmpz, fmpz_mod_poly_ctx, fmpz_poly, nmod_poly
from sympy import factorint, isprime

BIG_FACTORS = (3169,11,31,262321,1153,240813217,244471,31728277831,185221,79921351,
               27996893864560261,1161604415984302351)

SECTORS = {
    17: {7: (2, 9), 11: (6, 19341), 12: (6, 921)},
    # D=None takes the full odd part and checks the explicit factor list above.
    97: {74: (45, None), 84: (3, 28521), 96: (2, 49)},
}


def sign(a, p):
    z=pow(int(a)%p,(p-1)//2,p)
    return 0 if not z else (1 if z==1 else -1)


def frob_sign(U, G, p):
    z=U.pow_mod((p**G.degree()-1)//2,G)
    assert z in (0,1,p-1)
    return 0 if z==0 else (1 if z==1 else -1)


@lru_cache(maxsize=None)
def factor_row(p,b):
    X=nmod_poly([0,1],p)
    H=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
    a,L=H.factor()
    prod=nmod_poly([int(a)],p)
    odd=[]
    for G,e in L:
        prod*=G**e
        f=G.degree()
        assert f>0 and G.leading_coefficient()==1
        # Rabin's criterion; no black-box claim of irreducibility is needed.
        assert X.pow_mod(p**f,G)==X%G
        for ell in factorint(f):
            assert G.gcd(X.pow_mod(p**(f//ell),G)-X).degree()==0
        D=p**f-1
        D//=D&-D
        if G!=X-1 and X.pow_mod(D,G)==1:
            odd.append((G,e,D))
    assert prod==H
    return H,L,odd


def lift_generator(p,G,D,prec):
    C=fmpz_mod_poly_ctx(p**prec)
    g=C([int(t) for t in G])
    W=C([0,1])
    for _ in range(prec+1):
        W=W*(1-(W.pow_mod(D,g)-1)*pow(D,-1,p**prec))%g
    assert W.pow_mod(D,g)==1
    # Independent unramified Teich lift: p^f kills the principal correction modulo p².
    if prec==2:
        assert W==C([0,1]).pow_mod(p**G.degree(),g)
    assert nmod_poly([int(a)%p for a in W],p)==nmod_poly([0,1],p)
    return C,g,W


@lru_cache(maxsize=None)
def singular_table(p,b):
    _,_,odd=factor_row(p,b)
    assert len(odd)==(b in SECTORS[p])
    if not odd:
        return None
    G,e,D=odd[0]
    f,o=SECTORS[p][b]
    assert (G.degree(),e)==(f,1)
    X=nmod_poly([0,1],p)
    if o is not None:
        assert X.pow_mod(o,G)==1
        assert all(X.pow_mod(o//l,G)!=1 for l in factorint(o))
        D=o
    if (p,b)==(97,74):
        assert all(isprime(l) for l in BIG_FACTORS) and D==27*prod(BIG_FACTORS)
        assert all(X.pow_mod(D//l,G)!=1 for l in (3,)+BIG_FACTORS)
    C,g,W=lift_generator(p,G,D,2)
    step=W.pow_mod(pow(p,-1,D),g)
    assert step.pow_mod(p,g)==W
    A=C(0);Z=C(1); normal=[];low=[];raw=[]
    for k in range(1,(b+1)*p):
        Z=Z*step%g
        a,v=(k//p,1) if k%p==0 else (k,p)
        A=(A+v*pow(a,-1,p*p)*Z)%g
        if k<b*p: continue
        assert all(int(a)%p==0 for a in A)
        unit=nmod_poly([int(z)//p for z in A],p)
        # Shift by p^h only at h=1. At h>=2 it vanishes modulo p².
        normal.append(frob_sign(unit,G,p))
        low.append(frob_sign(unit+1,G,p))
        raw.append([int(step[i]) for i in range(G.degree())])
    assert len(normal)==p and 0 not in normal and 0 not in low
    return G,D,tuple(normal),tuple(low),tuple(raw[0])


@lru_cache(maxsize=None)
def harmonic_tree(p,T):
    """All positive H_m valuations; all live nodes kept, no depth truncation accepted."""
    powers=[p**k for k in range(T+1)]; M=powers[-1]
    # Full unit-row polynomial by forward differences in the binomial basis.
    s=0;vals=[0]
    for j in range(T):
        for r in range(1,p): s=(s+pow(p*j+r,-1,M))%M
        vals.append(s)
    C=[]
    while vals:
        C.append(vals[0]); vals=[(b-a)%M for a,b in zip(vals,vals[1:])]
    small=[0]
    for r in range(1,p):small.append((small[-1]+pow(r,-1,M))%M)
    layer=[(r,small[r]) for r in range(1,p) if small[r]%p==0]
    ans=[];Ptab=T
    while layer:
        if Ptab<4: raise RuntimeError('nonempty precision frontier')
        nxt=[]
        for n,h in layer:
            a=h;d=0
            while a%p==0 and d<Ptab: a//=p;d+=1
            assert 0<d<Ptab
            ans.append((n,d))
            t=powers[Ptab-1]
            r=[i for i in range(p) if (small[i]+h//p)%p==0]
            if not r: continue
            pref=(h//p+sum(C[k]*comb(n,k) for k in range(min(n,T)+1)))%t
            for i in range(max(r)+1):
                if i: pref=(pref+pow(p*n+i,-1,t))%t
                if i in r:
                    assert pref%p==0
                    nxt.append((p*n+i,pref))
        Ptab-=1;layer=nxt
    return sorted(ans)


def base_digits(n,p):
    q=n
    h=0;t=0
    while q>=p: t=q%p;q//=p;h+=1
    return q,h,t


def tame_root_part(n,p):
    m=n;a=0
    while m%p==0: m//=p;a+=1
    assert a%2==0 and isqrt(m)**2==m
    return m,a


def squareclass(n,p):
    """Return (valuation parity, angular sign) of the actual rational discriminant."""
    assert p in SECTORS and isqrt(n)**2==n and n%2==1
    if n<p:
        L=fmpz(lcm(*range(1,n+1)))
        F=fmpz_poly([L]+[L//j for j in range(1,n+1)])
        R=fmpz_poly([1]*n).resultant(F)
        v=0
        while R%p==0: R//=p;v+=1
        return v%2,sign(R,p)
    b,h,t=base_digits(n,p)
    m,_=tame_root_part(n,p)
    H,fac,O=factor_row(p,b)
    X=nmod_poly([0,1],p)
    r=0;D=nmod_poly([1],p);angular=1
    if O and X.pow_mod(m,O[0][0])==1:
        D,_,normal,low,_=singular_table(p,b)
        r=D.degree()
        angular=sign(D(1),p)*sign(D.resultant(D.derivative()),p)
        angular*=(low if h==1 else normal)[t]
    # In Res(S_m/D,H_b/D), dropping lc at an ODD remaining degree would be wrong.
    if (m-1-r)%2:
        angular*=sign(H.leading_coefficient(),p)
    for G,e in fac:
        if G==D or e%2==0:
            continue
        f=G.degree()
        if G==X-1:
            val=(m%p)*pow(int(D(1)),-1,p)%p
            angular*=sign(val,p)
        else:
            y=X.pow_mod(m,G)-1
            inv=((X-1)*D).pow_mod(p**f-2,G)
            q=(y*inv)%G
            angular*=frob_sign(q,G,p)
    assert angular in (-1,1)
    return r%2,angular


def q3(n):
    m=1<<(n.bit_length()-1)
    return 6*m<=4*n<7*m


def first_with_band(p,b,d,root_div,is_q3=True):
    # A finite actual anchor, with exact integer endpoint and square checks.
    for h in range(1,260):
        l=(p*b+d)*p**(h-1); u=l+p**(h-1)
        r=isqrt(l-1)+1
        r=(r+root_div-1)//root_div
        r+=(r+1)%2
        while (s:=r*root_div)**2<u and r*root_div - isqrt(l)<400*root_div:
            n=s*s
            if s%p and (not is_q3 or q3(n)):
                return s,n
            r+=2
    raise RuntimeError('expected an exact anchor')


def original_tame_resultant(n,p,precision):
    """Independent literal denominator fold over the original n (not the leading prefix)."""
    m,_=tame_root_part(n,p)
    assert m<=4000
    _,h,_=base_digits(n,p)
    M=p**precision
    A=[0]*m
    A[0]=p**h%M
    q=p**max(0,h-precision+1)
    for j in range(q,n+1,q):
        u=j
        v=p**h
        while u%p==0: u//=p; v//=p
        A[j%m]=(A[j%m]+v*pow(u,-1,M))%M
    if precision==1:
        return int(nmod_poly([1]*m,p).resultant(nmod_poly(A,p)))
    return int(fmpz_poly([1]*m).resultant(fmpz_poly(A))%M)


def original_regular_sign(n,p):
    """Independent finite resultant after deleting D, without factoring its complement J."""
    m,_=tame_root_part(n,p)
    b,_,_=base_digits(n,p)
    H,_,O=factor_row(p,b)
    X=nmod_poly([0,1],p)
    D=nmod_poly([1],p)
    if O and X.pow_mod(m,O[0][0])==1:
        D=O[0][0]
    J,R=divmod(H,D)
    assert not R
    lc=J.leading_coefficient()
    J*=pow(int(lc),-1,p)
    if J.degree()<=0: ans=1
    else:
        M=(X-1)*D*J
        T,R=divmod((X.pow_mod(m,M)-1)%M,(X-1)*D)
        assert not R
        ans=sign(J.resultant(T),p)
    ans*=sign(lc,p)**((m-1-D.degree())%2)
    if D.degree()>0: ans*=sign(D(1),p)*sign(D.resultant(D.derivative()),p)
    return ans


def harmonic_v(m,p):
    live=dict(harmonic_tree(p,18))
    digits=[]
    while m: digits.append(m%p);m//=p
    x=0
    for i in range(len(digits)-1,-1,-1):
        x=p*x+digits[i]
        if x not in live: return -i
    return live[x]


def actual_valuation(n,p):
    if n<p:
        L=fmpz(lcm(*range(1,n+1)))
        R=fmpz_poly([1]*n).resultant(fmpz_poly([L]+[L//j for j in range(1,n+1)]))
        v=0
        while R%p==0: R//=p;v+=1
        assert v==0
        return v
    m,a=tame_root_part(n,p)
    b,h,_=base_digits(n,p)
    X=nmod_poly([0,1],p)
    _,_,O=factor_row(p,b)
    d=O[0][0].degree() if O and X.pow_mod(m,O[0][0])==1 else 0
    return a+p**a*(d-h*(m-1))+(p**a-1)*(harmonic_v(m,p)-a)


def replay_examples():
    # Small actual dense resultants; precision raised only for the known singular anchor.
    count=0
    for p in SECTORS:
        for s in range(1,64,2):
            n=s*s
            if n<p:
                assert actual_valuation(n,p)==0
                assert squareclass(n,p)[0]==0
                continue
            m,a=tame_root_part(n,p)
            b,_,_=base_digits(n,p)
            _,_,O=factor_row(p,b)
            degree=O[0][0].degree() if O and nmod_poly([0,1],p).pow_mod(m,O[0][0])==1 else 0
            if degree and p==97: raise AssertionError("unexpected small singular input")
            val=original_tame_resultant(n,p,degree+1)
            assert val%p**degree==0 and val!=0
            assert squareclass(n,p)==(degree%2,sign(val//p**degree,p))
            assert actual_valuation(n,p)%2==degree%2
            count+=1
    # A ramified singular value: fold the ORIGINAL degree and compare against
    # the unramified prediction. The wild product itself is handled by the proof.
    n=2025*17**2
    v=original_tame_resultant(n,17,3)
    assert v%17**2==0 and v!=0
    assert squareclass(n,17)==(0,sign(v//17**2,17))
    count+=1
    print("direct original tame resultants",count,flush=True)
    for p in SECTORS:
        for b in SECTORS[p]:
            G,D,u,v,st=singular_table(p,b)
            root_div=D//3 if (p,b)==(97,74) else prod(l**((e+1)//2) for l,e in factorint(D).items())
            # Every reported example uses exact interval tests; no real logarithms.
            for t in range(4):
                s,n=first_with_band(p,b,t,root_div)
                r,z=squareclass(n,p)
                assert q3(n) and actual_valuation(n,p)%2==r
                assert original_regular_sign(n,p)*u[t]==z
                assert squareclass(n*p*p,p)==(r,z)
                if ((t==2 and (p,b) in ((17,7),(97,84))) or
                    (t==0 and (p,b) in ((17,11),(17,12),(97,74))) or
                    (t==1 and (p,b)==(97,96))):
                    print("anchor",p,b,t,s,n,r,z,"normalized unramified valuation",
                          actual_valuation(n,p)+base_digits(n,p)[1]*(n-1),flush=True)


def small_prime_desert():
    """A literal 97-witness outside the set of local witnesses through 41."""
    s=10846623619132546744783505370616949690562055017888157838772247726410160627137569597471579607487353738302586331101888273876305430035477871
    n=s*s
    assert len(str(n))==273 and q3(n) and squareclass(n,97)[0]==1
    assert actual_valuation(n,97)+base_digits(n,97)[1]*(n-1)==45
    # 2, 3 and 5 use the published-on-branch all-square/strict-Q3 criteria (#9,#569).
    for p in (7,11,13,17,19,23,29,31,37,41):
        b,_,_=base_digits(n,p)
        m,a=tame_root_part(n,p)
        X=nmod_poly([0,1],p)
        _,_,odd=factor_row(p,b)
        assert all(X.pow_mod(m,G)!=1 for G,_,_ in odd)
        if a:
            assert p in (11,31)
            assert not any(v>=2 and k%2 and isqrt(k)**2==k for k,v in harmonic_tree(p,45))
        assert original_regular_sign(n,p)==1
    print("273-digit anchor: square at all primes <=41, odd full valuation at 97",flush=True)


def controls():
    st=monotonic()
    for p in SECTORS:
        for b in range(1,p):
            _,_,O=factor_row(p,b)
            assert len(O)==(b in SECTORS[p])
            if b in SECTORS[p]:
                G,D,u,v,step=singular_table(p,b)
                print('sector',p,b,G.degree(),D,'normal',''.join('+' if a>0 else '-' for a in u),
                      'low',''.join('+' if a>0 else '-' for a in v),'step',step,flush=True)
        data=harmonic_tree(p,18)
        assert not any(isqrt(m)**2==m and m%2 for m,d in data)
        print('harmonic',p,len(data),data if len(data)<35 else (data[-1],max(d for _,d in data)),flush=True)
    replay_examples()
    small_prime_desert()
    print('seconds',monotonic()-st,'KiB',getrusage(RUSAGE_SELF).ru_maxrss,flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--degree',type=int)
    parser.add_argument('--prime',type=int,choices=[17,97],default=17)
    args=parser.parse_args()
    if args.degree:
        print(squareclass(args.degree,args.prime))
    else:
        controls()
