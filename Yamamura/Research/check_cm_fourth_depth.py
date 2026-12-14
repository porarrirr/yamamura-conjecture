"""Exact small controls for the signed CM half-product argument. Python 3 standard library."""
from itertools import product
from math import lcm, isqrt

def prime(p):
    return p>1 and all(p%k for k in range(2,isqrt(p)+1))

def lamb(w,n,M,d):
    # lambda(M F(x)) by direct mod-4 sparse arithmetic in Z/4[C_d].
    a = {}
    for j in range(n+1):
        if j==0: c=M%4
        else:
            v = j & -j
            c = (M//v)*pow(j//v,-1,4)%4
        if c:
            k = j*w%d
            a[k] = (a.get(k,0)+c)%4
    v = {}
    for i,b in a.items():
        v[2*i%d] = v.get(2*i%d,0)-b
        for j,c in a.items():
            v[(i+j)%d] = v.get((i+j)%d,0)+b*c
    assert all(x%2==0 for x in v.values())
    return {(i-2*w*M)%d for i,x in v.items() if x%4}

def norm_lamb(u,H,d):
    z=set()
    for k in H: z.symmetric_difference_update({x*k%d for x in u})
    return z

def half(z,N,g,d):
    w=set()
    for i in range(N//2):
        w.symmetric_difference_update({x*pow(g,i,d)%d for x in z})
    return w

def check_actual(q):
    n=q*q
    M=1<<(n.bit_length()-1)
    N=(q-1)&-(q-1)
    h=(q-1)//N
    assert 6*M<4*n<7*M and h>1
    H = [k for k in range(1,q) if pow(k,h,q)==1]
    H2 = [k+q*j for k in H for j in range(q)]
    g = next(k for k in range(2,q) if pow(k,(q-1)//2,q)==q-1)
    assert len(H)==h and sum(H)%q==0 and sum(H2)%n==0
    low=norm_lamb(lamb(1,n,M,q),H,q)
    high=norm_lamb(lamb(1,n,M,n),H2,n)
    # Upper relative sums are all lifts of nonzero residues, hence zero at zeta_n.
    assert all(all(((k+j*q) in high)==(k in high) for j in range(q)) for k in range(q))
    assert half(low,N,g,q)==set(range(1,q))
    # The common odd scalar (L/M) occurs an even number of times in z.
    # Check maximal denominator and rational monomial at every first-band prime power.
    L=lcm(*range(1,n+1))
    good=[]; split=[]; tot=0
    for p in range(3,n,2):
        if not prime(p): continue
        P=p
        while P*p<=n: P*=p
        if 2*P<=n or P==n: continue
        # As j divides L and p does not divide L/P, p | (L/j) iff P does not divide j.
        assert L%P==0 and L//P%p and all(j%P for j in range(1,n+1) if j!=P)
        assert (P*sum(H))%q==0 and (P*sum(H2))%n==0
        tot+=1
        if p%4==3:
            if pow(p,(q-1)//2,q)==q-1: good.append((p,P))
            if pow(p,h,q)==1: split.append((p,P))
    print("actual",q,"N",N,"first-band",tot,"nonres 3 mod4",good[:1],"split 3 mod4",split[:1])

def check_binary():
    cnt=0
    for N in [2,4,8,16]:
        m=N//2
        for v in product([0,1],repeat=N):
            w=list(v)
            for _ in range(m-1):
                w=[a^b for a,b in zip(w,w[1:]+w[:1])]
            v0=[a^b for a,b in zip(v,v[m:]+v[:m])]
            assert (not any(v0))==(len(set(w))==1)
            assert (not any(w))==(v[:m]==v[m:] and not sum(v[:m])%2)
            cnt+=1
    print("binary",cnt)

def check_mismatch():
    cnt=0
    for N in [2,4,8]:
        m=N//2
        for v in product(range(4),repeat=N):
            if any((v[i]-v[i+m])%2 for i in range(m)) or sum(v[:m])%2: continue
            for f in [1,2,4,8]:
                if f>N or v!=v[:N//f]*f:continue
                if sum(v)%4==2:
                    assert f==1 and any((v[i]-v[i+m])%4==2 for i in range(m))
                cnt+=1
    for x,y in product(range(64),repeat=2):
        if (x+y)%2:continue
        assert (((x+y)%4==2)^((x+3*y)%4==2))==bool(y%2)
    print("fourth",cnt)

def check_anti():
    cnt=0
    # b=i u, u in F_p; complex conjugation restriction is p^m-Frobenius.
    for p in range(3,300,4):
        if not prime(p):continue
        for m in [2,4,8,16,32,64,128]:
            for u in range(1,p):
                T=pow(-u*u,(p**m+1)//2,p)
                assert T==(-u*u)%p and pow(T,(p-1)//2,p)==p-1
                cnt+=1
    print("anti",cnt)

def check_sign():
    # At a single unramified p take a=p mod q and v_p(W) = r*k,
    # 1<=k<=8. In the high branch f=2 requires v_p(W)=0 mod 4.
    count=0
    for q in range(5,200,2):
        if not prime(q): continue
        for a in range(1,q):
            r=next(s for s in range(1,q) if pow(a,s,q)==1)
            f=r & -r
            for k in range(1,9):
                e=r*k
                if e%2 or (f==2 and e%4): continue
                sign=-1 if f>=4 and k%2 else 1
                assert pow(a,e//2,q)==sign%q
                count+=1
        # The ramified reduction Y=1 and T=|d|*xi*bar(xi).
        for b in range(1,q):
            for sign in (-1,1):
                d=pow(b,-2,q)
                abs_d=(sign*d)%q
                assert abs_d*b*b%q==sign%q
    print("ramified-sign",count)

if __name__=='__main__':
    check_binary()
    check_mismatch()
    check_anti()
    check_sign()
    for q in [7,29,41,59,83,113]:
        check_actual(q)
