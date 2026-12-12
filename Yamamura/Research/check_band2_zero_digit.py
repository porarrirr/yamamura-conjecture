"""Actual Band-2 zero lifts, without cyclotomic angle or degree-sized loops."""
from math import comb, gcd, isqrt, prod
from random import Random
from sys import argv


def band(n,p):
    a,P=0,1
    while P*p<=n:
        P*=p
        a+=1
    return a,P,n//P


def vp(a,p):
    assert a
    s=0
    while a%p==0:
        a//=p
        s+=1
    return s,a


def leg(a,p):
    c=pow(a%p,(p-1)//2,p)
    assert c in (0,1,p-1)
    return -1 if c==p-1 else c


def H(c,z,p):
    return sum(pow(z,j,p)*pow(j,-1,p) for j in range(1,c+1))%p


def first_digit(n,p):
    a,P,b=band(n,p)
    assert a and b==2 and p>=5 and pow(-2,n,p)==1
    c=n//(P//p)-2*p
    return ((pow(3,p,p*p)-3)//p+4*H(c,-2,p)+(a==1))%p


def local_unit(n,p,u):
    v,m=vp(n,p)
    M=pow(2,m,p)
    return m*m*pow(3*M,-1,p)*u%p


def angular_order(p):
    M=p*p
    return 3 if (1-pow(-2,p,M)-pow(3,p,M))%M==0 else 1


def local_full(n,p,d,u):
    """Exact discriminant valuation and leading residue in a Band-2 zero."""
    a,P,b=band(n,p)
    v,m=vp(n,p)
    assert b==2 and n%4==1 and pow(-2,n,p)==1
    r=angular_order(p)
    D=v-a*(n-1)+d
    deep=0
    for k in range(1,v+1):
        W=a+v-2*k+2
        e=p**(k-1)*(p-1)
        if d<=W:
            D+=e*d
        else:
            D+=e*W+p**(k-1)*r
            deep+=1
    assert D%2==(d+deep)%2
    return D,local_unit(n,p,u),deep

def moments(N,z,top,Q):
    # Segment of length N, with all powers h^j weighted by z^h.
    def append(L,R):
        a,x,A=L
        b,y,B=R
        powers=[pow(a,j,Q) for j in range(top+1)]
        C=[(A[j]+x*sum(comb(j,i)*powers[j-i]*B[i]
                       for i in range(j+1)))%Q for j in range(top+1)]
        return a+b,x*y%Q,C
    S=(0,1,[0]*(top+1))
    T=(1,z%Q,[1]+[0]*top)
    while N:
        if N&1:
            S=append(S,T)
        N//=2
        if N:
            T=append(T,T)
    return S[2]


def row_prefix(N,z,p,k):
    """Sum z^j/j for 1<=j<=N and p∤j, modulo p^k."""
    if N<1:
        return 0
    Q=p**k
    a,c=divmod(N,p)
    A=moments(a,z,k-1,Q)
    B=moments(a+1,z,k-1,Q) if c else A
    weights=[(-p)**j for j in range(k)]
    out=0
    for s in range(1,min(p-1,N)+1):
        inv=pow(s,-1,Q)
        C=B if s<=c else A
        v=sum(weights[j]*pow(inv,j+1,Q)*C[j] for j in range(k))
        out=(out+pow(z,s,Q)*v)%Q
    return out


def teich(x,p,k):
    return pow(x,p**(k-1),p**k)


def compressed(n,p,k,x=-2):
    a,P,b=band(n,p)
    Q=p**k
    z=teich(x,p,k)
    assert pow(z,p,Q)==z%Q
    out=P%Q
    for r in range(min(a,k-1)+1):
        out=(out+p**r*row_prefix(n//(P//p**r),z,p,k-r))%Q
    return out


def direct(n,p,k,x=-2):
    a,P,b=band(n,p)
    Q=p**k
    z=teich(x,p,k)
    out=P%Q
    for j in range(1,n+1):
        w,u=vp(j,p)
        if a-w<k:
            out=(out+p**(a-w)*pow(u,-1,Q)*pow(z,j,Q))%Q
    return out


def primes(maxp):
    s=[]
    for p in range(2,maxp+1):
        if all(p%q for q in s if q*q<=p):
            s.append(p)
    return s


def order(x,p):
    r=1
    for j in range(1,p):
        r=r*x%p
        if r==1:
            return j
    raise AssertionError


def square_multiple(d):
    t=1
    q=2
    while q*q<=d:
        e=0
        while d%q==0:
            d//=q
            e+=1
        t*=q**((e+1)//2)
        q+=1
    return t*d


def windows(p,a):
    l,h=2*p**a,3*p**a-1
    M=1<<(l.bit_length()-1)
    while M<=h:
        x,y=max(l,3*M//2+1),min(h,7*M//4-1)
        if x<=y:
            yield isqrt(x-1)+1,isqrt(y)
        M*=2


def scout():
    found={}
    for p in primes(421):
        if p<5:
            continue
        d=order(-2,p)
        if d%2==0:
            continue
        m=square_multiple(d)
        for a in range(1,7):
            for lo,hi in windows(p,a):
                for ram in (False,True):
                    t=p*m if ram else m
                    s=(lo+t-1)//t
                    s+=(s+1)%2
                    for q in range(s,min(hi//t+1,s+121),2):
                        n=(q*t)**2
                        if bool(n%p==0)!=ram or gcd(n,p**a)==p**a:
                            continue
                        u=first_digit(n,p)
                        kind=("ram" if ram else "tame", "first" if u else "zero")
                        if kind in found:
                            continue
                        r=compressed(n,p,7)
                        if r:
                            j,b=vp(r,p)
                            sign=leg(local_unit(n,p,b),p)
                            if not u:
                                kind+=("odd" if j%2 else "even",sign)
                            if kind not in found:
                                found[kind]=(q*t,n,p,a,d,j,b,sign)
                                print(kind,found[kind],flush=True)
                if (("ram","first") in found and ("tame","zero","even",1) in found
                    and any(k[:3]==("tame","zero","odd") for k in found)
                    and any(k[:2]==("ram","zero") for k in found)):
                    return found
    return found

def standard_controls():
    rng=Random(796)
    case=0
    for p in (5,7,11,13,17,19,31):
        for i in range(12):
            a=rng.randrange(1,4)
            n=rng.randrange(2*p**a,3*p**a)
            k=rng.randrange(1,5)
            x=rng.randrange(1,p)
            z=teich(x,p,k)
            assert compressed(n,p,k,x)==direct(n,p,k,x)
            for r in range(5):
                N=rng.randrange(300)
                Q=p**k
                want=[sum(pow(z,j,Q)*j**d for j in range(N))%Q for d in range(r+1)]
                assert moments(N,z,r,Q)==want
            if pow(-2,n,p)==1:
                assert compressed(n,p,2)%p==0
                assert compressed(n,p,2)//p==first_digit(n,p)
            case+=1
    print("direct harmonic / moment-tree controls",case,5*case,flush=True)


def digit_checks():
    ct=zeros=0
    for p in primes(280):
        if p<5:
            continue
        vals={}
        h=0;x=1
        vals.setdefault(h,[]).append(0)
        for c in range(1,p):
            x=-2*x%p
            h=(h+x*pow(c,-1,p))%p
            vals.setdefault(h,[]).append(c)
        for V in vals.values():
            assert len(V)<=1+p//3
            for c,d in zip(V,V[1:]):
                assert d-c>=3 or (c,d)==(0,2)
            zeros+=len(V)*(len(V)-1)//2
        for a in (1,2,3):
            for c in range(p):
                n=(2*p+c)*p**(a-1)
                z=teich(-2,p,2)
                # A direct level-one sum, independent of the finite-log shortcut.
                large=sum(pow(z,j,p)*pow(j,-1,p)
                          for j in range(1,2*p+c+1) if j%p)%p
                div=(z+z*z*pow(2,-1,p*p))%(p*p)//p
                raw=(div+large+(a==1))%p
                beta=((pow(3,p,p*p)-3)//p+4*H(c,-2,p)+(a==1))%p
                assert raw==beta
                ct+=1
    print("all first digits via direct level-one sum",ct,"equal partial-log pairs",zeros,flush=True)


def anchors():
    # All exact actual Q3 odd squares. The depth comes from independent
    # Teichmuller digits, not from a stationary angular sign.
    data=[
        (5,11,1,5,-1,0),
        (83,2657,1,224,-1,0),
        (461,99577,1,98294,None,0),
        (675,11,2,5,-1,0),
        (1895,11,2,7,1,0),
        (2565,19,1,17,1,2),
        (10659,19,2,8,-1,2),
        (324481,59,3,42,1,0),
    ]
    for s,p,d,u,sign,v in data:
        assert all(p%j for j in range(2,isqrt(p)+1))
        n=s*s
        M=1<<(n.bit_length()-1)
        assert s%2 and 6*M<4*n<7*M
        assert pow(2,n,p)==p-1 and vp(n,p)[0]==v
        assert first_digit(n,p)==(u if d==1 else 0)
        r=compressed(n,p,d+1)
        j,w=vp(r,p)
        assert (j,w)==(d,u), (s,p,j,w)
        a,P,b=band(n,p)
        assert v==0 or d<=a-v+2
        D,U,deep=local_full(n,p,d,u)
        assert not deep and D==v-a*(n-1)+p**v*d
        assert (sign is None or leg(U,p)==sign) and leg(U,p)==leg(6*u,p)
        print("actual Q3 Band-2 zero",s,n,p,"a,c",a,n//(P//p)-2*p,
              "degree/critical depth",v,d,"digit/unit",u,U,
              "local square",D%2==0 and leg(U,p)==1,flush=True)
    n,p=1895**2,109
    assert band(n,p)[2]==2 and leg(3*(pow(2,n,p)+1),p)==-1

def triangular_controls():
    rng=Random(802)
    ct=0
    for p in (5,7,11,19,41):
        A=5
        for r in range(1,A+1):
            for _ in range(3):
                B=rng.randrange(2*p**(r-1),3*p**(r-1))
                n0=B*p**(A-r+1)
                M=p**(r+1)
                base=compressed(n0,p,r+1)
                for c in range(p):
                    n=(p*B+c)*p**(A-r)
                    actual=compressed(n,p,r+1)
                    expected=p**r*pow(-2,B,p)*H(c,-2,p)
                    assert (actual-base)%M==expected%M
                    ct+=1
    print("fresh-digit triangular identities",ct,flush=True)


def tower_controls():
    returns=0
    for s,p,d,u,sign in [(5,11,1,4,-1),(675,11,2,5,-1),(1895,11,2,7,1),
                         (324481,59,3,42,1),(10659,19,2,8,-1)]:
        n=s*s
        a,P,b=band(n,p)
        assert d<=a and vp(n,p)[0]<=a-d+2
        R=(compressed(n,p,d+1)-P)%p**(d+1)
        assert vp(R,p)==(d,u)
        for h in range(1,33):
            N=n*p**(2*h)
            assert compressed(N,p,d+1)==R
            ah,_,_=band(N,p)
            assert d<=ah-vp(N,p)[0]+2
            assert leg(local_unit(N,p,u),p)==leg(6*u,p)==sign
            M=1<<(N.bit_length()-1)
            if 6*M<4*N<7*M:
                returns+=1
    print("degree-prime tower controls",160,"strict Q3 returns",returns,flush=True)


if __name__=="__main__":
    if argv[1:]==["--scout"]:
        scout()
    else:
        standard_controls()
        digit_checks()
        anchors()
        triangular_controls()
        tower_controls()
