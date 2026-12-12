"""Composite auxiliary Hilbert row without factoring the Lucas norm."""
from argparse import ArgumentParser
from math import gcd
from resource import getrusage, RUSAGE_SELF
from time import monotonic

from flint import fmpz_poly, fmpz, fmpz_mod_poly_ctx, nmod_poly
from sympy import isprime, jacobi_symbol, primerange


def lucas_coordinate(q):
    assert q>3 and isprime(q)
    a,b=0,1
    for _ in range(q):
        a,b=b,a+b
    N=2*b-a
    assert N%2==1 and N*N-5*a*a==-4 and gcd(a,N)==1
    R=(3+2*pow(a,-1,N))*pow(2,-1,N)%N
    assert (R*R-3*R+1)%N==0 and pow(R,q,N)==1 and gcd(R-1,N)==1
    return N,R


def prime_cyclotomic(q,N):
    # For the F rather than LF form, all harmonic denominators must be units.
    # The order-q anchor proves that every prime dividing N is 1 modulo q.
    assert all(N%p for p in primerange(q+1,q*q+1) if p%q==1)


def relative_norm(q,N,mark):
    n=q*q
    N=fmpz(N)
    # Work in the full cyclic group ring; reduction by Phi_(q^2) is needed
    # only after the full orbit product is invariant.
    tick=monotonic()
    m=int(N)
    inv=[pow(j,-1,m) for j in range(1,n+1)]
    full=[1+inv[-1],*inv[:-1]]
    A=fmpz_poly(full)
    mod=N
    del full,inv
    mark("rational cyclic input",round(monotonic()-tick,2))
    products=0
    def multiply(a,b):
        nonlocal products
        c=a*b
        z=fmpz_poly([(c[i]+c[i+n])%mod for i in range(n)])
        products+=1
        mark("cyclic product",products)
        return z
    def twist(a,k):
        if k==0:
            return a
        s=(1+q*k)%n
        return fmpz_poly([a[(j*s)%n] for j in range(n)])
    # twist with parameter k substitutes X -> X^(1-q*k);
    # using the inverse generator is immaterial for the full orbit.
    def orbit(k):
        if k==1:
            return A
        b=orbit(k//2)
        c=multiply(b,twist(b,k//2))
        return multiply(c,twist(A,k-1)) if k%2 else c
    B=orbit(q)
    last=n-q
    for r in range(1,q):
        z=B[last+r]
        assert all(B[r+j*q]==z for j in range(q))
    off=B[last]
    U=fmpz_poly([(B[j*q]-off)%mod for j in range(q-1)])
    L=fmpz_poly([sum((A[i+j*q] for j in range(q)),fmpz(0))%mod
                 for i in range(q)])
    return L,U


def orientation(q,N,R,L,U,mark):
    M=(q-1)//2
    generator=3
    assert pow(generator,M,q)==q-1 and all(
        pow(generator,(q-1)//p,q)!=1 for p in (2,7,17) if (q-1)%p==0)
    C=fmpz_mod_poly_ctx(N)
    pair=(C(list(L)),C(list(U)))
    r=[pow(R,pow(generator,j,q),N) for j in range(q-1)]
    oriented=[]
    for row in pair:
        values=[int(row(x)) for x in r]
        G=1
        for x in values:
            G=G*x%N
        g=gcd(G,N)
        mark("whole modulus harmonic content",g)
        assert g==1
        chars=[]
        for j in range(M):
            i=(-j)%M
            together=fmpz(values[i]*values[i+M]%N)
            jbit=together.jacobi(fmpz(N))
            assert jbit in (-1,1)
            chars.append(int(jbit==-1))
        assert (-1)**sum(chars)==fmpz(G).jacobi(fmpz(N))
        oriented.append(chars)
    return oriented


def projected(q,profile):
    M=(q-1)//2
    X=nmod_poly([0,1],2)
    D=nmod_poly([1],2)
    for p in (7,17):
        if M%p==0:D*=1+X**(((q-1) if q==953 else M)//p)
    return (D*nmod_poly(profile,2))%(X**M+1)


def mask(q,w):
    return sum(int(w[i])<<i for i in range((q-1)//2))


def check_small(q,N,R,L,U):
    c=fmpz_mod_poly_ctx(N)
    F=c([1]+[pow(j,-1,N) for j in range(1,q*q+1)])
    x=c([0,1])
    for k in (1,2,q-1):
        y=pow(R,k,N)
        g=x**q-y
        assert int(c(list(L))(y))==int(F(y))
        if isprime(N):
            assert int(c(list(U))(y))==int(g.resultant(F%g))


def exact_reference(q,N,R,L,U,mark):
    C=fmpz_mod_poly_ctx(N)
    X=C([0,1])
    source=C([1]+[pow(j,-1,N) for j in range(1,q*q+1)])
    target=[C(list(z)) for z in (L,U)]
    for k in (1,q-1):
        r=pow(R,k,N)
        mod=X**q-r
        B=source%mod
        assert int(source(r))==int(target[0](r))
        def twist(a,i):
            z=pow(R,i,N)
            return C([int(v)*pow(z,j,N)%N for j,v in enumerate(a)])
        def prod_orbit(k):
            if k==1:
                return B
            p=prod_orbit(k//2)
            w=(p*twist(p,k//2))%mod
            return (w*twist(B,k-1))%mod if k%2 else w
        norm=prod_orbit(q)
        assert norm.degree()<=0 and norm[0]==target[1](r)
        for row in target:
            v=int(row(r))*int(row(pow(r,-1,N)))%N
            assert fmpz(v).jacobi(fmpz(N))==int(jacobi_symbol(v,N))
        mark("independent binomial reduction and wild norm verified at phase",k)


def actual953_rows():
    q,n,p=953,953**2,1907
    low=[]
    cnt=0
    for r in primerange(3,n+1):
        if r%q!=1:
            continue
        P=r
        while P*r<=n:
            P*=r
        b=n//P
        if b==1:
            continue
        cnt+=1
        X=nmod_poly([0,1],r)
        H=nmod_poly([pow(j,-1,r) for j in range(1,b+1)],r)
        Q=H.gcd(X.pow_mod(n,H)-1)
        if Q(1)==0:
            Q//=X-1
        if Q.degree():
            low.append((r,[int(x) for x in Q.coeffs()]))
    assert low==[(p,[268,1259,1])] and cnt==39 and p% n!=1
    for r,digit in [(1461,551),(1094,404)]:
        pp=p*p
        z=pow(r,p,pp)
        assert pow(z,q,pp)==1
        val=p
        curr=1
        for j in range(1,n+1):
            curr=curr*z%pp
            a=p*pow(j,-1,pp) if j%p else pow(j//p,-1,pp)
            val+=a*curr
        assert val%pp==p*digit
    v=[]
    for k in range((q-1)//2):
        values=[pow(1461,pow(3,(k+t)%((q-1)//2),q),p) for t in (0,329)]
        one=1
        two=1
        for r in values:
            one=one*(1+r)%p
            two=two*(3-r-pow(r,-1,p))%p
        a,b=(pow(z,(p-1)//2,p) for z in (one,two))
        assert a in (1,p-1) and b in (1,p-1)
        v.append((int(a==p-1),int(b==p-1)))
    return [projected(q,[r[i] for r in v]) for i in range(2)]


def character_screen953(N):
    # The needed symbol is (p/N), not (N/p).
    q,n=953,953**2
    cnt=0
    odd=[]
    for p in primerange(3,n//2+1):
        if p==q or fmpz(p).jacobi(fmpz(N))!=-1:
            continue
        power=p
        while power*p<=n:
            power*=p
        b=n//power
        if b==1:
            continue
        X=nmod_poly([0,1],p)
        H=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
        f=H.gcd(X.pow_mod(n,H)-1)
        if f(1)==0:
            f//=X-1
        if f.degree():
            fs=[g.degree() for g,e in f.factor()[1]]
            if any(d%2 for d in fs):
                odd.append((p,fs))
        cnt+=1
    assert cnt==19003 and not odd
    print("negative-Jacobi eligible below-degree screen",cnt,"no odd-degree contacts",flush=True)


def run(q):
    tick=monotonic()
    def mark(*args):
        print(q,*args,"elapsed",round(monotonic()-tick,2),
              "rss KiB",getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
    N,R=lucas_coordinate(q)
    prime_cyclotomic(q,N)
    mark("auxiliary norm bits",N.bit_length(),"root",R)
    L,U=relative_norm(q,N,mark)
    if q==113:
        check_small(q,N,R,L,U)
    exact_reference(q,N,R,L,U,mark)
    p=orientation(q,N,R,L,U,mark)
    w=[projected(q,r) for r in p]
    signs=[(-1)**sum(r) for r in p]
    print("rational packet Jacobi signs",signs,flush=True)
    if q==113:
        m=[mask(q,r) for r in w]
        # Either real labeling at the inverse root reverses the auxiliary word.
        expected=[0x95534b8d8ce569,0x2b05b3d33d0f7c]
        re=[nmod_poly([(u>>((-i)%56))&1 for i in range(56)],2) for u in expected]
        assert m==expected or m==[mask(q,r) for r in re]
    X=nmod_poly([0,1],2)
    phi=((X**119+1)*(X+1)//((X**7+1)*(X**17+1)))**4 if q==953 else ((X**7+1)//(X+1))**8
    print([(hex(mask(q,r)),sum(map(int,r.coeffs())),str(r.gcd(phi))) for r in w],
          flush=True)
    if q==953:
        assert signs==[-1,1]
        character_screen953(N)
        a,b=actual953_rows()
        X=nmod_poly([0,1],2)
        CYC=X**476+1
        Matrix=[a,(b+w[0])%CYC,nmod_poly([],2),w[1]]
        Det=(a*w[1])%CYC
        assert Det.gcd(phi)==1
        print("full actual two-probe matrix",list(map(hex,[mask(q,z) for z in Matrix])),
              "unit determinant",flush=True)
    return w


if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument("--q",type=int,choices=[113,953],default=113)
    args=cli.parse_args()
    run(args.q)
