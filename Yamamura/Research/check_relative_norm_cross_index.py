"""Exact checks for relative-norm cross indices of actual F_{q^2}."""
from math import comb, gcd, isqrt, lcm, prod
from sympy import isprime, primitive_root


def ring(q, a, mod=None):
    d = q**a
    step = d//q
    size = d-step
    def red(v):
        w = [0]*d
        for i,c in enumerate(v):
            w[i%d] += c
        for r in range(step):
            for j in range(q-1):
                w[r+j*step] -= w[r+size]
        return tuple(c if mod is None else c%mod for c in w[:size])
    def mul(x,y):
        w = [0]*(2*size-1)
        for i,c in enumerate(x):
            if c:
                for j,b in enumerate(y):
                    if b:
                        w[i+j] += c*b
        return red(w)
    def sig(x,k):
        w=[0]*d
        for i,c in enumerate(x): w[i*k%d]+=c
        return red(w)
    def power(x,k):
        y=red([1])
        while k:
            if k&1: y=mul(y,x)
            k//=2
            if k: x=mul(x,x)
        return y
    def sub(x,y): return red([u-v for u,v in zip(x,y)])
    return red,mul,sig,power,sub


def actual_values(q, mod=None):
    n=q*q
    if mod is None:
        L=lcm(*range(1,n+1)); c=[L]+[L//j for j in range(1,n+1)]
    else:
        # q^2 F_n, with q-integral rational coefficients.
        c=[n]
        for j in range(1,n+1):
            a=j; b=0
            while a%q==0: a//=q; b+=1
            c.append(q**(2-b)*pow(a,-1,mod)%mod)
    r1,m1,s1,p1,d1=ring(q,1,mod)
    r2,m2,s2,p2,d2=ring(q,2,mod)
    a=r1(c); b=r2(c)
    beta=r2([1])
    for j in range(q): beta=m2(beta,s2(b,1+j*q))
    assert all(v==0 for i,v in enumerate(beta) if i%q)
    beta=r1(beta[::q])
    reala=m1(a,s1(a,q-1)); realb=m1(beta,s1(beta,q-1))
    return a,beta,reala,realb,(r1,m1,s1,p1,d1)


def vp(x,p):
    assert x!=0
    k=0
    while x%p==0: k+=1; x//=p
    return k


def pi_valuation(v,q,precision):
    # Basis 1,pi,...,pi^(q-2) with pi=zeta_q-1. Distinct weights mod q-1.
    mod=q**precision; e=q-1
    w=[sum(v[i]*comb(i,j) for i in range(j,e))%mod for j in range(e)]
    return min((e*vp(c,q)+j for j,c in enumerate(w) if c),default=e*precision)


def local_checks(q):
    a,b,ar,br,(red,mul,sig,power,sub)=actual_values(q,q**4)
    e=q-1; m=e//2; ap=power(a,q); arp=power(ar,q)
    for k in range(1,q):
        for j in range(1,q):
            assert pi_valuation(sub(sig(b,k),sig(ap,j)),q,4)==2*e+1
            assert pi_valuation(sub(sig(br,k),sig(arp,j)),q,4)==3*e+2
    return e*e


def norm(x,q,ops):
    red,mul,sig,_,_=ops; v=red([1])
    for k in range(1,q): v=mul(v,sig(x,k))
    assert all(c==0 for c in v[1:]); return v[0]


def exact_checks(q):
    a,b,ar,br,ops=actual_values(q); red,mul,sig,power,sub=ops
    e=q-1; m=e//2
    U=norm(a,q,ops); V=norm(b,q,ops)
    assert U>0 and V>0
    Jc=prod(abs(norm(sub(b,sig(power(a,q),j)),q,ops)) for j in range(1,q))
    Jr2=prod(abs(norm(sub(br,sig(power(ar,q),j)),q,ops)) for j in range(1,m+1))
    Jr=isqrt(Jr2); assert Jr*Jr==Jr2
    assert vp(Jc,q)==e*(2*e+1)
    assert vp(Jr,q)==m*(3*m+1)
    M=prod(p for p in range(2,q*q+1) if isprime(p) and p!=q and band_one(q*q,p))
    assert gcd(Jc,M)==1
    assert Jr%M**(m*m)==0
    kc=Jc//q**(e*(2*e+1)); kr=Jr//(q**(m*(3*m+1))*M**(m*m))
    assert kc%gcd(U,V)==0 and kr%gcd(U,V)==0
    print('exact',q,'v_q',vp(Jc,q),vp(Jr,q),'stripped bits',kc.bit_length(),kr.bit_length())


def band_one(n,p):
    r=p
    while r*p<=n:r*=p
    return n//r==1


def split_counts(q,p):
    assert isprime(p) and p>q*q and (p-1)%(q*q)==0
    n=q*q; z=pow(int(primitive_root(p)),(p-1)//n,p)
    co=[1]+[pow(i,-1,p) for i in range(1,n+1)]
    def ev(x):
        v=0
        for c in reversed(co): v=(v*x+c)%p
        return v
    vals={j:ev(pow(z,j,p)) for j in range(1,n)}
    a=[vals[q*i] for i in range(1,q)]
    b=[prod(vals[i+q*j] for j in range(q))%p for i in range(1,q)]
    r=[a[i-1]*a[q-i-1]%p for i in range(1,(q+1)//2)]
    t=[b[i-1]*b[q-i-1]%p for i in range(1,(q+1)//2)]
    upper=[vals[j] for j in vals if j%q]
    upperreal=[vals[j]*vals[n-j]%p for j in range(1,(n+1)//2) if j%q]
    eq=lambda u,v:sum(x==y for x in u for y in v)
    # Scaling F to A cancels in the power comparison. In the old indices it is a unit.
    return (eq(a,upper),eq(r,upperreal),eq([pow(x,q,p) for x in a],b),
            eq([pow(x,q,p) for x in r],t),a.count(0),upper.count(0))


def main():
    total=sum(local_checks(q) for q in (5,7,11,13,17))
    print('q-adic conjugate pairs checked for each index:',total)
    for q in (5,7): exact_checks(q)
    for q,p,oldc,oldr in ((5,151,1,0),(5,601,1,0),(7,197,1,0),(7,491,1,0),
                         (29,10093,4,1),(29,33641,1,1),(5,701,0,1)):
        row=split_counts(q,p); assert row==(oldc,oldr,0,0,0,0); print('split',q,p,row)
    print('PASS')

if __name__=='__main__':main()
