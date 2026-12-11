"""Exact chirp search for marked ACTUAL content in fully split primes."""
from argparse import ArgumentParser
from time import monotonic
from resource import RUSAGE_SELF, getrusage

from flint import nmod_poly
from sympy import isprime, primerange, primitive_root


def q3(n):
    P=1<<(n.bit_length()-1)
    return 6*P<=4*n<7*P


def inv_mod_list(n,p,m=None):
    assert n<p
    v=[0]*(n+1)
    v[1]=1
    for i in range(2,n+1):
        v[i]=-(p//i)*v[p%i]%p
    if m is not None:
        assert m==p*p
        return [(x*(2-i*x))%m for i,x in enumerate(v)]
    return v


def chirps(n,z,m):
    # A_j=z^(h*j²) and B_j=1/A_j. Their step ratios progress by z and z^-1.
    h=(n+1)//2
    zh=pow(z,h,m)
    zi=pow(z,-1,m)
    u=v=1
    ru,rv=zh,pow(zh,-1,m)
    C,D=[1]*n,[1]*n
    for j in range(1,n):
        u=u*ru%m
        v=v*rv%m
        C[j],D[j]=u,v
        ru=ru*z%m
        rv=rv*zi%m
    return C,D


def cyclic_mul(a,b,m):
    k=len(a)
    c=(nmod_poly(a,m)*nmod_poly(b,m)).coeffs()
    c=[int(x) for x in c]
    return [(c[i] if i<len(c) else 0)+(c[i+k] if i+k<len(c) else 0) for i in range(k)]


def eval_split(n,p,z,m=None):
    m=p if m is None else m
    A,B=chirps(n,z,m)
    v=inv_mod_list(n,p,None if m==p else m)
    u=cyclic_mul([(1+v[n])%m]+[v[i]*A[i]%m for i in range(1,n)],B,m)
    return [c*x%m for c,x in zip(u,A)]


def classify(q,p,j):
    t=j%q
    if not t:
        return 0
    return 1 if pow(t,(q-1)//2,q)==1 else -1


def try_pair(q,p):
    n=q*q
    z=pow(int(primitive_root(p)),(p-1)//n,p)
    vals=eval_split(n,p,z)
    roots=[j for j in range(1,n) if not vals[j]]
    # At either conductor the relevant label is the exponent relative to
    # its own primitive root, not j%q when j is a multiple of q.
    labs={classify(q,p,j if j%q else j//q) for j in roots}
    if labs=={1,-1}:
        pm=p*p
        w=pow(z,p,pm)
        assert pow(w,n,pm)==1
        v=eval_split(n,p,w,pm)
        if any(v[j]==0 for j in roots):
            deep=True
            word=None
        else:
            deep=False
            word=1
            for j in range(1,n):
                y=v[j]//p if not vals[j] else vals[j]
                word=word*y%p
        unit=None if deep else pow(word,(p-1)//2,p)
        print("PAIR",q,p,(p-1)//n,z,roots,[v[j]//p for j in roots],word,unit,flush=True)
        return roots,unit
    return None


def geometric(a,b,r):
    # Return (a**b, 1+a+...+a**(b-1)) in a monic quotient.
    p=r.modulus()
    if b==0:
        return nmod_poly([1],p),nmod_poly([],p)
    v,w=geometric(a,b//2,r)
    w=(w+v*w)%r
    vv=v*v%r
    return ((vv*a)%r,(w+vv)%r) if b%2 else (vv,w)


def blocked_below(n,d,p):
    P=p
    while P*p<=n:
        P*=p
    e0=P//p
    b,u=divmod(n//e0,p)
    a=inv_mod_list(p-1,p)
    base=[0]*d
    for r in range(1,p):
        base[(r*e0)%d]=(base[(r*e0)%d]+a[r])%p
    shifts=[0]*d
    for j in range(b):
        shifts[(j*P)%d]+=1
    v=cyclic_mul(base,shifts,p)
    for r in range(1,u+1):
        j=(b*P+r*e0)%d
        v[j]+=a[r]
    m=p*p
    v=[p*(x%p) for x in v]
    v[0]=(v[0]+P)%m
    for j in range(1,b+1):
        i=j*P%d
        v[i]=(v[i]+pow(j,-1,m))%m
    return v


def direct_below(n,d,p):
    # Slow independent reference: only the two possible denominator depths.
    P=p
    while P*p<=n:
        P*=p
    m=p*p
    out=[0]*d
    out[0]=P%m
    small=P//p
    a=inv_mod_list(p-1,p)
    for j in range(1,n//small+1):
        i=j*small%d
        out[i]=(out[i]+(p*a[j%p] if j%p else pow(j//p,-1,m)))%m
    return out


def full_below_pair(q,p,z,exps,expected=None):
    n=q*q
    assert isprime(q) and isprime(p) and q%4==3 and q3(n)
    assert (p-1)%q==0 and p<n and p%4==3 and pow(p,q-1,n)!=1
    assert pow(z,q,p)==1 and z!=1
    m=p*p
    w=pow(z,p,m)
    assert pow(w,q,m)==1
    a=blocked_below(n,q,p)
    if q<=1811:
        assert direct_below(n,q,p)==a
    C,D=chirps(q,w,m)
    v=cyclic_mul([a[i]*C[i]%m for i in range(q)],D,m)
    v=[x*y%m for x,y in zip(v,C)]
    sing=[i for i in range(1,q) if v[i]%p==0]
    assert sing==exps and {classify(q,p,j) for j in sing}=={1,-1}
    digits=[v[j]//p for j in sing]
    assert all(digits)
    # Independent scalar evaluations at precisely the lifted singular roots.
    for j in sing:
        x=pow(w,j,m)
        u=0
        for c in reversed(a):
            u=(u*x+c)%m
        assert u==v[j]
    # Independent scalar block calculation never uses coefficient folds.
    ea=p
    while ea*p<=n:
        ea*=p
    base=ea//p
    l,u=divmod(n//base,p)
    inv=inv_mod_list(p-1,p)
    for j,U in zip(sing,digits):
        y=pow(w,j,m)
        x=pow(y,base,m)
        r=int(x%p)
        rho=pow(r,p,p)
        t,c1,c2=1,0,0
        for k in range(1,p):
            t=t*r%p
            c1+=t*inv[k]
            if k<=u:
                c2+=t*inv[k]
        # rho != 1 here, since p and q are coprime, and j is nonzero.
        slow_sum=(pow(rho,l,p)-1)*pow(rho-1,-1,p)%p
        h=pow(x,p,m)
        top=1
        total=ea+p*(c1*slow_sum+pow(rho,l,p)*c2)
        for k in range(1,l+1):
            top=top*h%m
            total+=top*pow(k,-1,m)
        assert total%m==p*U
    low=1
    for i in range(1,q):
        low=low*(v[i]%p or v[i]//p)%p
    P=p
    while P*p<=n:
        P*=p
    b=n//P
    X=nmod_poly([0,1],p)
    K=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
    c=int(K[b-1])
    K=K*pow(c,-1,p)
    _,f=geometric(X,q,K)
    gcd_lower=f.gcd(K)
    # The harmonic polynomial is in X^P, but P≡1 modulo q.
    assert gcd_lower==nmod_poly([-pow(z,sing[0],p),1],p)*nmod_poly([-pow(z,sing[1],p),1],p)
    _,g=geometric(pow(X,q,K),q,K)
    assert g.gcd(K)==nmod_poly([1],p)
    up=int(K.resultant(g))*pow(c,n-q,p)%p
    # Independent quotient check. Isolate the whole lower-torsion
    # support of K, with multiplicities, before inverting X^q-1.
    zq=X.pow_mod(q,K)-1
    coprime=K
    while True:
        H=coprime.gcd(zq)
        if H.degree()==0:
            break
        coprime=coprime//H
    repeated=K.degree()-coprime.degree()
    other=pow(q,repeated,p)
    if coprime.degree()>0:
        Z=X.pow_mod(q,coprime)-1
        # Dividing by Z is not needed: multiplicativity of resultant.
        denominator=int(coprime.resultant(Z))
        numerator=int(coprime.resultant(X.pow_mod(n,coprime)-1))
        other=other*numerator*pow(denominator,-1,p)%p
    assert other*pow(c,n-q,p)%p==up
    norm=low*up%p
    word=pow(norm,(p-1)//2,p)
    out=(q,p,b,z,[pow(z,i,p) for i in sing],digits,low,up,norm,word)
    print("BARE ACTUAL",out,flush=True)
    if expected is not None:
        assert out==expected
    return out


def search(qmax,kmax):
    checked=0
    found=[]
    for q in primerange(7,qmax+1):
        n=q*q
        if q%4!=3 or not q3(n):
            continue
        for k in range(2,kmax+1,4):
            p=k*n+1
            if not isprime(p):
                continue
            t=try_pair(q,p)
            if t is not None:
                found.append((q,p))
            checked+=1
    print("searched",checked,"pairs",found,flush=True)


def witness_unit(n,p,expected):
    P=p
    while P*p<=n:
        P*=p
    b=n//P
    K=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
    c=int(K[b-1])
    K=K*pow(c,-1,p)
    _,f=geometric(nmod_poly([0,1],p),n,K)
    U=int(K.resultant(f))*pow(c,n-1,p)%p
    assert (b,U)==expected and pow(U,(p-1)//2,p)==p-1


def controls():
    # Prime-power denominator controls at multiple depths.
    for n in (25,49,81,121,441,841):
        for p in map(int,primerange(3,min(n,37))):
            if n%p:
                assert blocked_below(n,n,p)==direct_below(n,n,p)
    # Verify the split chirp directly at two depths, on all roots.
    for n,p,z in ((9,19,4),(25,101,16),(49,197,16)):
        if pow(z,n,p)!=1 or z==1:
            continue
        for m in (p,p*p):
            w=pow(z,p,m)
            v=eval_split(n,p,w,m)
            for j in range(n):
                x=pow(w,j,m)
                assert v[j]==(1+sum(pow(x,k,m)*pow(k,-1,m) for k in range(1,n+1)))%m
    rows=(
      ((1811,3623,25,[641,918]), (1811,3623,905,25,[1705,1323],[3121,2897],2592,1878,2087,3622),1762,1157),
      ((7307,102299,16384,[302,4477]), (7307,102299,521,16384,[64415,82597],[33108,93088],59385,98393,56322,1),80134,29200),
      ((10691,21383,25,[671,4659]), (10691,21383,5345,25,[14863,10016],[2005,18742],665,3660,17621,21382),416,None),
      ((121607,729643,64,[58637,113902]), (121607,729643,20267,64,[596920,584262],[265461,489549],143083,263348,398078,1),709411,152506),
      ((321311,1927867,729,[14936,288683]), (321311,1927867,53551,729,[1518981,1233025],[1527141,1629614],930086,54170,1810309,1927866),None,None),
    )
    for args,exp,shift,sqrt in rows:
        full_below_pair(*args,exp)
        q,p,_,_,_,digits,_,_,word,_=exp
        if shift is not None:
            u,v=digits
            assert shift==word*(u-1)*(v-1)*pow(u*v,-1,p)%p
            if sqrt is not None:
                assert sqrt*sqrt%p==shift
        if q in (121607,321311):
            assert q%24==23 and p%24==19
            assert [pow(r,(p-1)//2,p) for r in (2,3,q)]==[p-1]*3
    assert pow(322272,2,729643)==398078
    assert pow(14956,2,102299)==56322
    witness_unit(7307**2,11,(2,2))
    witness_unit(121607**2,11,(6,8))
    assert all((11**i-1)%121607 for i in range(1,6))
    print("five exact actual pairs, two independent regular witnesses")


def search_below(qmax,kmax,triple=False):
    hits=[]
    checked=0
    for q0 in primerange(7,qmax+1):
        q=int(q0)
        n=q*q
        if not q3(n) or (q%24!=23 if triple else q%4!=3):
            continue
        for k in (range(6,kmax+1,24) if triple else range(2,kmax+1,4)):
            p=k*q+1
            if p>=n or not isprime(p):
                continue
            z=pow(int(primitive_root(p)),k,p)
            A,B=chirps(q,z,p)
            b=n//p
            v=inv_mod_list(b,p)
            out=cyclic_mul([0]+[v[i]*A[i]%p if i<=b else 0 for i in range(1,q)],B,p)
            roots=[j for j in range(1,q) if out[j]%p==0]
            checked+=1
            if {classify(q,p,j) for j in roots}=={1,-1}:
                hits.append((q,p,z,roots))
                print("candidate",q,p,z,roots,flush=True)
    print("below-degree searched",checked,"actual projected hits",hits,flush=True)


if __name__=="__main__":
    cmd=ArgumentParser()
    cmd.add_argument("--qmax",type=int,default=0)
    cmd.add_argument("--kmax",type=int,default=66)
    cmd.add_argument("--above",action="store_true")
    cmd.add_argument("--triple",action="store_true")
    a=cmd.parse_args()
    t=monotonic()
    if not a.qmax:
        controls()
    elif a.above:
        search(a.qmax,a.kmax)
    else:
        search_below(a.qmax,a.kmax,a.triple)
    print(round(monotonic()-t,3),getrusage(RUSAGE_SELF).ru_maxrss)
