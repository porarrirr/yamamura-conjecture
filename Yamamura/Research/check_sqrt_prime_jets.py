"""Exact BSGS harmonic jets at large split primes (python-flint and SymPy)."""
from math import comb,isqrt,prod
from time import monotonic
from resource import getrusage,RUSAGE_SELF
from flint import fmpz_mod_poly_ctx
from sympy import factorint,isprime


def batch_inv(values,mod):
    partial=[1]
    for v in values:
        partial.append(partial[-1]*v%mod)
    u=pow(partial[-1],-1,mod)
    out=[0]*len(values)
    for i in range(len(values)-1,-1,-1):
        out[i]=u*partial[i]%mod
        u=u*values[i]%mod
    return out


def weighted_prefix(a,r,shift,mod,weights=1,block_width=None):
    """Return sum_{j=1}^r a^j/(shift+j)^k for k=1..weights."""
    if not r:
        return [0]*weights
    B=block_width or isqrt(r)
    B=max(1,min(r,B))
    q,tail=divmod(r,B)
    ctx=fmpz_mod_poly_ctx(mod)
    pw=[1]
    for _ in range(B):
        pw.append(pw[-1]*a%mod)

    def tree(lo,hi):
        if hi-lo==1:
            return ctx([pw[lo]]),ctx([lo,1])
        n=(lo+hi)//2
        A,C=tree(lo,n)
        B,D=tree(n,hi)
        return A*D+B*C,C*D

    P,Q=tree(1,B+1)
    points=[(shift+u*B)%mod for u in range(q)]
    inv=batch_inv(list(map(int,Q.multipoint_evaluate(points))),mod)
    scales=[1]
    for _ in range(q):
        scales.append(scales[-1]*pw[-1]%mod)
    denominator=inv.copy()
    answer=[]
    step=Q.derivative()
    for j in range(weights):
        actual=list(map(int,P.multipoint_evaluate(points)))
        answer.append((-1)**j*sum(v*d*w for v,d,w in zip(actual,denominator,scales))%mod)
        if j+1<weights:
            P=(P.derivative()*Q-(j+1)*P*step)*pow(j+1,-1,mod)
            denominator=[d*u%mod for d,u in zip(denominator,inv)]
    power=scales[-1]
    for j in range(1,tail+1):
        power=power*a%mod
        u=pow(shift+B*q+j,-1,mod)
        v=u
        for k in range(weights):
            answer[k]=(answer[k]+power*v)%mod
            v=v*u%mod
    return answer


def moments(a,B,m,mod):
    if not B:
        return [0]*m,1
    h=B//2
    V,u=moments(a,h,m,mod)
    W=[(V[j]+u*sum(comb(j,i)*pow(h,j-i,mod)*V[i] for i in range(j+1)))%mod
       for j in range(m)]
    u=u*u%mod
    if B%2:
        W=[(w+u*pow(2*h,j,mod))%mod for j,w in enumerate(W)]
        u=u*a%mod
    return W,u


def blocked(a,J,p,m,prefix=weighted_prefix):
    mod=p**m
    B,r=divmod(J,p)
    if not B:
        return prefix(a,r,0,mod)[0]
    W,u=moments(pow(a,p,mod),B,m,mod)
    V=prefix(a,p-1,0,mod,m)
    total=sum((-p)**j * W[j]*V[j] for j in range(m))
    return (total+u*prefix(a,r,p*B,mod)[0])%mod


def jet(p,n,e,x,k,prefix=weighted_prefix):
    assert 0<k<p
    z=pow(x,p**(k-1),p**k)
    total=p**e
    for t in range(min(k,e+1)):
        d=p**(e-t)
        a=pow(z,d,p**(k-t))
        total+=p**t*blocked(a,n//d,p,k-t,prefix)
    return total%(p**k)


def direct_jet(p,n,e,x,k):
    z=pow(x,p**(k-1),p**k)
    total=p**e
    for i in range(1,n+1):
        j=i
        t=e
        while j%p==0:
            j//=p
            t-=1
        if t<k:
            total+=p**t*pow(j,-1,p**(k-t))*pow(z,i,p**(k-t))
    return total%p**k


def prime_after(x):
    p=x+(3-x)%8
    while not isprime(p):
        p+=8
    return p


def probe_degree(p):
    d=(p-1)//2
    for l in factorint(d):
        while d%l==0 and pow(p-2,d//l,p)==1:
            d//=l
    assert pow(p-2,d,p)==1 and d>1
    step=prod(l**((e+1)//2) for l,e in factorint(d).items())
    for e in range(3,9):
        low,hi=2*p**e,3*p**e
        for K in range(low.bit_length()-1,hi.bit_length()):
            lo=max(low,3*(1<<K)//2)
            end=min(hi,7*(1<<K)//4)
            if lo>=end:continue
            mid=isqrt((lo+end)//2)
            j=(mid//step)|1
            for t in range(-3,4):
                s=(j+2*t)*step
                n=s*s
                if lo<=n<end and s%p and pow(p-2,n,p)==1:
                    r=n//p**(e-1)-2*p
                    if 0<r<p:
                        return s,e,K,r,d
    raise AssertionError("no suitable Band-2 degree")


def fq_check(p,e,r,width=None):
    q=(pow(3,p-1,p*p)-1)//p
    H=weighted_prefix(p-2,r,0,p,1,width)[0]
    return (int(e==1)+3*q+4*H)%p


def target_cell(p,d,r,u):
    step=prod(l**((j+1)//2) for l,j in factorint(d).items())
    for e in range(5,13):
        low=(2*p*p+r*p+u)*p**(e-2)
        high=low+p**(e-2)
        for K in range(low.bit_length()-1,high.bit_length()):
            a=max(low,3*(1<<K)//2)
            b=min(high,7*(1<<K)//4)
            if a>=b:
                continue
            r0=(isqrt(a-1)+step)//step
            r0|=1
            for t in (0,2):
                s=(r0+t)*step
                n=s*s
                if a<=n<b and s%p and pow(p-2,n,p)==1:
                    return s,e,K
    raise AssertionError("strict Q3 cell not reached")


def dense_prefix(a,r,shift,mod,weights=1):
    ans=[0]*weights
    v=1
    for j in range(1,r+1):
        v=v*a%mod
        u=pow(shift+j,-1,mod)
        q=u*v%mod
        for t in range(weights):
            ans[t]=(ans[t]+q)%mod
            q=q*u%mod
    return ans


def deep_control():
    for base in (10**6,10**6+100,10**6+200,10**6+300,10**6+400):
        p=prime_after(base)
        assert p%8==3 and all(p%u for u in range(3,isqrt(p)+1,2))
        _,_,_,_,d=probe_degree(p)
        c=3*((pow(3,p-1,p*p)-1)//p)%p
        power=1
        for r in range(p):
            if r:
                power=power*(p-2)%p
                c=(c+4*power*pow(r,-1,p))%p
            if c==0:
                break
        else:
            continue
        assert fq_check(p,3,r)==0
        D=2*p+r
        j0=jet(p,D*p*p,3,p-2,3)
        assert j0%p**2==0
        assert j0==jet(p,D*p*p,3,p-2,3,dense_prefix)
        v=j0//p**2
        a=pow(p-2,D*p,p)
        out={}
        for u in range(p):
            if u:
                a=a*(p-2)%p
                v=(v+a*pow(u,-1,p))%p
            sign=pow(-3*v,(p-1)//2,p)
            if not sign or sign in out:
                continue
            s,e,K=target_cell(p,d,r,u)
            got=jet(p,s*s,e,p-2,3)
            assert got==v*p**2
            out[sign]=(u,s,e,K,v)
            if len(out)==2:
                assert p==1000003 and r==245811 and d==500001
                assert out=={1:(0,1498618505494039026045,7,140,854314),
                             p-1:(1,1498618505494373026713,7,140,658593)}
                print("even valuation opposite full classes",p,r,d,out,flush=True)
                return p,r,d,out
    raise AssertionError("wanted a stable split branch with both angular signs")


def main():
    start=monotonic()
    controls=0
    for p in (5,7,11,17,29,47):
        for u in (1,2,p-2):
            for m in range(1,5):
                P=p**m
                for r in (0,1,(p-1)//2,p-1):
                    shift=p*17
                    exp=[sum(pow(u,j,P)*pow(shift+j,-k,P) for j in range(1,r+1))%P
                         for k in range(1,m+1)]
                    for w in (None,1,3):
                        assert exp==weighted_prefix(u,r,shift,P,m,w)
                    controls+=1
    jet_controls=0
    for p in (5,7,11,17):
        for e in (1,2):
            for b in (1,2,p-1):
                n=b*p**e+min(p**e-1,37)
                for k in (2,3,4):
                    assert jet(p,n,e,p-2,k)==direct_jet(p,n,e,p-2,k)
                    jet_controls+=1
    print("weighted controls / direct original jets",controls,jet_controls,flush=True)
    q=prime_after(10**6)
    t0=monotonic()
    slow=0
    power=1
    for j in range(1,q):
        power=power*(q-2)%q
        slow=(slow+power*pow(j,-1,q))%q
    slowtime=monotonic()-t0
    t0=monotonic()
    assert slow==weighted_prefix(q-2,q-1,0,q)[0]
    print("million-term dense vs fast",slow,slowtime,monotonic()-t0,flush=True)
    for x,k in ((10**6,4),(10**8,3),(10**10,3),(10**12,2)):
        p=prime_after(x)
        assert p%8==3 and all(p%u for u in range(3,isqrt(p)+1,2))
        s,e,K,r,d=probe_degree(p)
        n=s*s
        t0=monotonic()
        j=jet(p,n,e,p-2,k)
        assert j%p==0
        delta=fq_check(p,e,r,((5*isqrt(r))//4)+1)
        assert delta==j//p%p and delta!=0
        if x==10**10:
            mod=p*p
            full=((1-pow(p-2,p,mod)-pow(3,p,mod))%mod)//p
            xinv=pow(p-2,-1,p)
            reflected=weighted_prefix(xinv,p-1-r,0,p)[0]
            delta2=(3*((pow(3,p-1,mod)-1)//p)+4*(full+(p-2)*reflected))%p
            assert delta2==delta
        print("strict Q3",p,s,e,K,r,d,k,j,"first",delta,"seconds",monotonic()-t0,flush=True)
    deep_control()
    print("elapsed",monotonic()-start,"peak KiB",getrusage(RUSAGE_SELF).ru_maxrss)


if __name__=="__main__":
    main()
