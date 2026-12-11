"""Exact norm-one projection and a higher-digit falsification."""
from math import lcm
from flint import fmpz_poly, nmod_poly
from sympy import primerange, isprime, factorint


def add(x,y,M):
    return (x[0]+y[0])%M,(x[1]+y[1])%M


def mul(x,y,t,M):
    a,b=x;c,d=y
    return (a*c-b*d)%M,(a*d+b*c+t*b*d)%M


def tr(x,t,M):
    return (2*x[0]+t*x[1])%M


def powx(j,t,M):
    a=(1,0)
    b=(0,1)
    while j:
        if j&1:a=mul(a,b,t,M)
        b=mul(b,b,t,M)
        j//=2
    return a


def harmonic(g,r,t,M):
    a=(0,0)
    for j in range(g,0,-1):
        a=mul(a,(0,1),t,M)
        a=add(a,(pow(j,-r,M),0),M)
    return mul(a,(0,1),t,M)


def bd(d,t,M):
    ans=1
    a,b=2,t
    for _ in range(1,(d+1)//2):
        ans=(ans+b)%M
        a,b=b,(t*b-a)%M
    return ans


def lift(d,t,p,k):
    M=p
    for _ in range(1,k):
        # Derivative via a first-order finite difference at modulus p².
        c=(bd(d,t+p,p*p)-bd(d,t,p*p))//p
        assert c%p!=0
        M2=p*M
        y=bd(d,t,M2)
        assert y%M==0
        t+=M*((-y//M)*pow(c,-1,p)%p)
        M=M2
    assert bd(d,t,M)==0
    return t


def chi(x,p):
    return 0 if x%p==0 else 1 if pow(x%p,(p-1)//2,p)==1 else -1


def norm(x,t,M):
    a,b=x
    return (a*a+t*a*b+b*b)%M


def logarithm(t,p,k):
    # Return -log(-(t-2)^((p-1)/2))/p truncated at precision p^k.
    M=p**k
    r=pow(t-2,(p-1)//2,p*M)
    assert (r+1)%p==0
    a=(r+1)//p
    return sum(p**(j-1)*pow(a,j,M)*pow(j,-1,M)
               for j in range(1,k+1))%M


def predicted(n,p,t,k,c=1):
    M=p**k
    g=p-n
    w=c*t+(t-2)*logarithm(t,p,k)
    for r in range(1,k+1):
        w+=p**(r-1)*tr(harmonic(g-1,r,t,M),t,M)
    return w%M


def check_anchor():
    p,n,d=41,21,7
    q=lift(d,30,p,3)
    M=p*p
    P=harmonic(n,1,q,M)
    outputs={}
    for t in range(p):
        c=1+p*t
        F=add((c,0),P,M)
        assert F[0]%p==F[1]%p==0
        v=tr(mul(F,(0,1),q,M),q,M)
        assert v==predicted(n,p,q,2,c)
        a,b=(x//p for x in F)
        assert (a,b)!=(0,0)
        sign=chi(norm((a,b),q,p),p)
        if v==0:
            assert sign==-1
        outputs[t]=(v//p,sign)
    assert sum(a==0 for a,s in outputs.values())==1
    den=lcm(*range(1,n+1))
    f=fmpz_poly([den]+[den//i for i in range(1,n+1)])
    res=int(fmpz_poly([1]*n).resultant(f))
    assert res%(p*p)==0 and res%(p**3)!=0
    _,s=outputs[0]
    print("n=21 p=41 trace digit / orbit sign actual",outputs[0],
          "trace-zero shift",next(t for t,pair in outputs.items() if pair[0]==0))


def panel():
    count=0
    fail3=None
    for p in primerange(7,126):
        for d in range(3,p+1,2):
            if (p+1)%d:continue
            for t0 in range(p):
                if chi(t0*t0-4,p)!=-1 or bd(d,t0,p):continue
                t=lift(d,t0,p,4)
                assert powx(p,t,p**3)==(t%(p**3),p**3-1)
                for n in range(d,p,2*d):
                    F=add((1,0),harmonic(n,1,t,p**3),p**3)
                    truth=tr(mul(F,(0,1),t,p**3),t,p**3)
                    assert truth%p**2==predicted(n,p,t,2)
                    if truth!=predicted(n,p,t,3) and fail3 is None:
                        fail3=(n,p,d,t0,truth,predicted(n,p,t,3))
                    count+=1
    assert fail3
    return count,fail3


def half_row_gate():
    rows=candidates=actual=0
    first=None
    for n in range(3,160,2):
        p=2*n-1
        if not isprime(p):continue
        for t0 in range(p):
            if chi(t0*t0-4,p)!=-1 or bd(n,t0,p):continue
            t=lift(n,t0,p,2)
            a,b=add((1,0),harmonic(n,1,t,p),p)
            sigma=((a+t*b)%p,(-b)%p)
            ainv=(t%p,p-1)
            c,d=mul(ainv,sigma,t,p)
            L=logarithm(t,p,1)
            rhs=mul((3+L,0),((1-t)%p,1),t,p)
            assert ((a-c)%p,(b-d)%p)==rhs
            if (a,b)==(0,0):
                assert (3+L)%p==0
                actual+=1
                first=first or (n,p,t0)
            candidates+=(3+L)%p==0
            rows+=1
    return rows,candidates,actual,first



def ppow(x,j,t,M):
    a=(1,0)
    while j:
        if j&1:a=mul(a,x,t,M)
        x=mul(x,x,t,M)
        j//=2
    return a


def heval(n,x,t,M):
    y=(0,0)
    for j in range(n,0,-1):
        y=add(mul(y,x,t,M),(pow(j,-1,M),0),M)
    return mul(y,x,t,M)


def scalar_log(x,p,t,k):
    M=p**(k+1)
    sign=ppow(x,(p+1)//2,t,M)
    assert sign in [(1,0),(M-1,0)]
    eps=1 if sign==(1,0) else -1
    u=-eps*pow(tr(x,t,M)-2,(p-1)//2,M)%M
    assert u%p==1
    v=((1-u)//p)%(p**k)
    return sum(p**(j-1)*v**j*pow(j,-1,p**k)
               for j in range(1,k+1))%(p**k)


def filter_rows():
    count={}; comparable=[]
    for p in primerange(5,161):
        M=p**3
        for t in range(p):
            if chi(t*t-4,p)!=-1:continue
            if any(powx((p+1)//q,t,p)==(1,0) for q in factorint(p+1)):
                continue
            gen=powx(p**2,t,M)
            assert ppow(gen,p+1,t,M)==(1,0)
            break
        else:
            raise AssertionError("norm-one generator absent")
        for k,n in [(k,(p+1)//k) for k in (2,4,6,8,10,12)
                    if (p+1)%k==0 and (p+1)//k%2==1 and (p+1)//k>1]:
            xi=ppow(gen,n,t,M)
            for j in range(1,n):
                z=ppow(gen,j,t,M)
                x=ppow(z,k,t,M)
                F=add((1,0),heval(n,x,t,M),M)
                approx=(1+pow(n,-1,p),0)
                l=[]
                for r in range(k):
                    w=mul(z,ppow(xi,r,t,M),t,M)
                    L=scalar_log(w,p,t,2)
                    l.append(L)
                    wi=ppow(w,p,t,M)
                    approx=add(approx,((1-wi[0])*L,-wi[1]*L),p)
                assert (F[0]%p,F[1]%p)==approx
                assert sum(l)%p==scalar_log(x,p,t,1)
                if k==2:
                    c=1+pow(n,-1,p*p)
                    q=(-(c%p)*pow(2,-1,p))%p
                    assert (approx==(0,0))==(l[0]%p==l[1]%p==q)
                    s=tr(z,t,p*p)
                    trace=(c*s+(s-2)*l[0]+(s+2)*l[1])%(p*p)
                    assert tr(mul(F,z,t,p*p),t,p*p)==trace
                    B=predicted(n,p,tr(x,t,M),2)
                    assert tr(mul(F,x,t,p*p),t,p*p)==B
                    eta=(s*s-4)%(p*p)
                    ang=(trace*trace-(2*B-s*trace)**2*pow(eta,-1,p*p))
                    assert ang%(p*p)==(4*norm(F,tr((0,1),t,M),p*p))%(p*p)
                    if trace%p==B%p==0:
                        a0,b0=trace//p,B//p
                        ang=(a0*a0-(2*b0-s*a0)**2*pow(eta,-1,p))%p
                        assert all(a%p==0 for a in F)
                        assert ang==(4*norm(tuple(a//p for a in F),t,p))%p
                    if sum(l)%p==(-c)%p and approx!=(0,0):
                        comparable.append((n,p,tr(x,t,p),l[0]%p,l[1]%p))
                count[k]=count.get(k,0)+1
    assert comparable
    return sorted(count.items()),comparable[0]



def q3_anchor():
    n,p,t=49,97,3
    M=p*p
    gen=powx(p,t,M)
    assert ppow(gen,98,t,M)==(1,0) and ppow(gen,14,t,M)!=(1,0)
    rows=[]
    for j in range(1,(n+1)//2):
        z=ppow(gen,j,t,M)
        x=ppow(z,2,t,M)
        a=scalar_log(z,p,t,1)
        b=scalar_log(((-z[0])%M,(-z[1])%M),p,t,1)
        F=add((1,0),heval(n,x,t,p),p)
        assert F!=(0,0) and not (a==b==(-3*pow(2,-1,p))%p)
        if (a+b+3)%p==0:
            rows.append((j,a,b,tr(x,t,p),j%7!=0))
    assert rows==[(9,9,85,16,True),(14,76,18,41,False),(18,94,0,60,True)]
    den=lcm(*range(1,n+1))
    f=fmpz_poly([den]+[den//i for i in range(1,n+1)])
    res=int(fmpz_poly([1]*n).resultant(f))
    assert res%p==55 and chi(n*res,p)==-1
    print("actual Q3 false positives (two upper, one lower):",rows,
          "scaled nonsquare unit",n*res%p)



def actual_half_row_angular():
    for q,p,expected,expected_sign in [(7,97,21,-1),(41,3361,803,-1),(59,6961,2349,1)]:
        n=q*q
        assert p==2*n-1 and isprime(p)
        K=n.bit_length()-1
        assert 6*2**K<=4*n<7*2**K
        F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
        S=nmod_poly([1]*n,p)
        v=int(S.resultant(F))*n%p
        assert v==expected and chi(v,p)==expected_sign
        M=p*p
        qs=list(factorint(p+1))
        for t in range(p):
            if chi(t*t-4,p)!=-1 or any(powx((p+1)//r,t,p)==(1,0) for r in qs):
                continue
            gen=powx(p,t,M)
            assert ppow(gen,p+1,t,M)==(1,0)
            break
        else:
            raise AssertionError("norm-one generator absent")
        z=(1,0)
        product=1
        for j in range(1,(n+1)//2):
            z=mul(z,gen,t,M)
            a=scalar_log(z,p,t,1)
            b=scalar_log(((-z[0])%M,(-z[1])%M),p,t,1)
            A,B=(3+a+b)%p,(b-a)%p
            product=product*(A*A+tr(z,t,p)*A*B+B*B)%p
        assert n*product%p==v
        print("actual half-row full unit",n,p,v,expected_sign,
              (next(i for i in range(p) if i*i%p==v) if expected_sign==1 else None))

if __name__=="__main__":
    check_anchor()
    q3_anchor()
    actual_half_row_angular()
    print("near-degree trace rows and first naive p³ failure:",panel())
    print("half-row gate rows, candidates, actual and first:",half_row_gate())
    print("filter rows and first sum-only false positive:",filter_rows())
