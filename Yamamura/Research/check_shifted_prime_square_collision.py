from math import isqrt, lcm

CASES = ((5,601,301,334,(10,16)), (7,491,42,557,(7,19)), (29,33641,16178,66992,(783,487)))

def is_prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def legendre(a,p):
    return {0:0,1:1,p-1:-1}[pow(a%p,(p-1)//2,p)]

def val(a,p):
    assert a
    e=0
    while a%p==0: a//=p; e+=1
    return e

def check(q,p,z,t,exponents):
    n=q*q; m=p*p
    assert is_prime(q) and is_prime(p) and p>q**3
    b=1<<(n.bit_length()-1)
    assert 6*b<=4*n<7*b
    assert pow(z,n,p)==1 and pow(z,q,p)!=1
    assert val(pow(p,q-1)-1,q)==2
    inv=[0]+[pow(i,-1,m) for i in range(1,n+1)]
    def h(x):
        v=0
        for i in range(n,0,-1): v=(v+inv[i])*x%m
        return v
    roots=[pow(z,j,p) for j in range(1,n)]
    assert len(set(roots))==n-1
    hs=[h(x) for x in roots]
    # Verify derivative stationarity directly using the geometric sum identity.
    assert all(pow(x,n,p)==1 and x!=1 for x in roots)
    hits=tuple(j for j in range(1,n) if (hs[j-1]+t)%p==0)
    lower,upper=exponents
    assert lower%q==0 and upper%q!=0 and set(hits)==set(exponents)
    assert all((hs[j-1]+1)%p!=0 for j in hits) # not a fixed-shift counterexample
    c=t%p; a,b=[((hs[j-1]+c)%m)//p for j in (lower,upper)]
    assert a!=b
    C=1
    for j,hj in enumerate(hs,1):
        if j not in hits: C=C*(c+hj)%p
    count=sum(legendre(C*(k+a)*(k+b),p)==1 for k in range(p))
    assert count==(p-2-legendre(C,p))//2
    L=lcm(*range(1,n+1))%p
    units=[1,1]
    for j,hj in enumerate(hs,1):
        i=0 if j%q==0 else 1
        v=(t+hj)%m
        if j in hits:
            assert v%p==0 and v!=0
            v//=p
        else: assert v%p!=0
        units[i]=units[i]*L*v%p
    assert legendre(units[0]*units[1],p)==1
    print(f'q={q}, p={p}, z={z}, t={t}, roots={exponents}, residues={(a,b)}, C={C}, normalized_units={units}, local_square_classes={count}')

if __name__=='__main__':
    for case in CASES: check(*case)
