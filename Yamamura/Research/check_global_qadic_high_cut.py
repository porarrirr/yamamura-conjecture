from math import gcd, isqrt

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a

def rem(a,b,p):
    a = a[:]; k = len(b)-1; inv = pow(b[-1],-1,p)
    for i in range(len(a)-1,k-1,-1):
        c = a[i]*inv%p
        if c:
            for j in range(k):
                a[i-k+j] = (a[i-k+j]-c*b[j])%p
        a[i]=0
    return trim(a[:k])

def pgcd(a,b,p):
    while b:
        a,b=b,rem(a,b,p)
    return a

def phi_qj(q,j):
    z=q**(j-1)
    return [int(i%z==0) for i in range((q-1)*z+1)]

def evaluate(a,x,M):
    v=0
    for c in reversed(a):
        v=(v*x+c)%M
    return v

def order(a,m):
    assert gcd(a,m)==1
    x=a%m; k=1
    while x!=1:
        x=x*a%m; k+=1
    return k

def depth(a,q):
    assert a>0
    z=0
    while a%q==0:
        z+=1;a//=q
    return z

def cutoff(n,q,tmax,b=1):
    ans=-1
    for t in range(tmax+1):
        l=0
        while q**l*(q**l+1)*b*q**t<=n:
            ans=max(ans,l+t);l+=1
    return ans

def control(n,q,b,p):
    assert n==q**(2*b) and prime(p) and p%q==1
    assert pow(p,q-1,q*q)!=1
    e=0; power=1
    while power*p<=n:
        e+=1;power*=p
    M=p*p
    # Actual normalized harmonic coefficients modulo p^2.
    a=[0]*q; a[0]=power%M
    step=p**max(e-1,0)
    for k in range(step,n+1,step):
        z=k;v=0
        while z%p==0:
            z//=p;v+=1
        a[k%q]=(a[k%q]+p**(e-v)*pow(z,-1,M))%M
    g=next(x for x in range(2,p) if pow(x,q,p)==1)
    rows=[]
    for i in range(1,q):
        x=pow(g,i,p)
        z=(x-(pow(x,q,M)-1)*pow(q*pow(x,q-1,p),-1,p))%M
        assert pow(z,q,M)==1
        v=evaluate(a,z,M)
        if v%p==0:
            assert v!=0
            rows.append((x,z,v,v//p))
    assert len(rows)%2==1
    h=([1]+[pow(k,-1,p) for k in range(1,n+1)] if e==0 else
       [0]+[pow(k,-1,p) for k in range(1,n//power+1)])
    for j in range(2,b+1):
        assert len(pgcd(h,rem(phi_qj(q,j),h,p),p))==1
    for j in range(b+1,2*b+1):
        assert order(p,q**j)>len(h)-1 or len(pgcd(h,rem(phi_qj(q,j),h,p),p))==1
    C=cutoff(n,q,0)
    assert C==b-1 and pow(p,q-1,q*q)!=1
    print(n,p,e,n//power,rows,'q-lift',pow(p,q-1,q*q),'C',C)
    return rows

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def phi_general(d):
    vals={1:[-1,1]}
    for z in divisors(d)[1:]:
        a=[-1]+[0]*(z-1)+[1]
        for v in divisors(z)[:-1]:
            b=vals[v]; k=len(b)-1; out=[0]*(len(a)-k)
            for i in range(len(a)-1,k-1,-1):
                c=a[i];out[i-k]=c
                for j in range(k+1):a[i-k+j]-=c*b[j]
            assert not any(a);a=out
        vals[z]=a
    return vals[d]

def main():
    assert control(81,3,2,1039)==[(898,1029508,569372,548)]
    assert control(101**4,101,2,607)==[(370,300228,168746,278)]
    checks=hits=0
    for n in (81,225,441,729):
        qs=[q for q in divisors(n) if prime(q)]
        for p in (3,5,7,11,13,17,19,31,53,1039):
            e=0;power=1
            while power*p<=n:e+=1;power*=p
            h=([1]+[pow(k,-1,p) for k in range(1,n+1)] if e==0 else [0]+[pow(k,-1,p) for k in range(1,n//power+1)])
            for d in divisors(n)[1:]:
                d0=d
                while d0%p==0:d0//=p
                if d0==1:continue
                f=order(p,d0)
                if f>len(h)-1:continue
                phi=[x%p for x in phi_general(d0)]
                hit=len(pgcd(h,rem(phi,h,p),p))>1
                checks+=1
                if not hit:continue
                hits+=1
                for q in qs:
                    if d0%q:continue
                    j=depth(d0,q); tmax=max([depth(r-1,q) for r in qs if r!=q]+[0])
                    C=cutoff(n,q,tmax,order(p,q))
                    k=max(1,j-C)
                    assert C>=0 and pow(p,q-1,q**k)==1
                    if f%2: assert pow(p,(q-1)//(2**depth(q-1,2)),q**k)==1
    assert (checks,hits)==(111,3)
    print('PASS mixed actual root checks',checks,'hits',hits)

if __name__ == "__main__":
    main()
