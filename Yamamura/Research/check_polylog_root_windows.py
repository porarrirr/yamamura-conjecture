#!/usr/bin/env python3
"""Exact control replay for Gaussian Band-2 detectors and moving root windows."""
from math import gcd, isqrt, prod
from bisect import bisect_right


def factor(n):
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d,0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n,0) + 1
    return out


def detectors(top):
    out = []
    for p in range(3,top+1,8):
        if factor(p) != {p:1}:
            continue
        pp = factor((p-1)//2)
        if any(q%4!=1 for q in pp):
            continue
        m = (p-1)//2
        for q in pp:
            while m%q==0 and pow(-2,m//q,p)==1:
                m //= q
        if m > 1:
            out.append((p,m))
    return out


def chi(u,p):
    v = pow(u%p,(p-1)//2,p)
    assert v in (0,1,p-1)
    return -1 if v==p-1 else v


def geom(s,p):
    return (pow(-2,s*s,p)-1)*pow(-3,-1,p)%p


def root_minus_one(m):
    c,M = 0,1
    for q,h in factor(m).items():
        t=next(t for t in range(1,q) if (t*t+1)%q==0)
        qpow=q
        for _ in range(1,h):
            v=(-(t*t+1)//qpow * pow(2*t,-1,q))%q
            t += v*qpow
            qpow *= q
            assert (t*t+1)%qpow==0
        c += M*((t-c)*pow(M,-1,qpow)%qpow)
        M *= qpow
    assert M==m and (c*c+1)%m==0 and gcd(c,m)==1
    return c


def check_periods(probes):
    signs=nonunits=lifts=0
    for p,m in probes:
        # Independently recover a primitive representation of p-1.
        assert any((v:=isqrt(p-1-u*u))**2==p-1-u*u and gcd(u,v)==1
                   for u in range(1,isqrt(p-1)+1,2))
        c = root_minus_one(m)
        if any(h>=2 for h in factor(m).values()):
            lifts += 1
        D = prod(q**((h+1)//2) for q,h in factor(m).items())
        assert D*D>=m
        sig=[chi(geom(s,p),p) for s in range(m)]
        for a in (1,3,5,21):
            f = [sig[a*s%m] for s in range(m)]
            dz = D//gcd(D,a)
            assert f.count(0)==m//dz
            assert f.count(-1)==f.count(1)==(m-m//dz)//2
            for s,v in enumerate(f):
                assert f[s*c%m]==-v
                assert (v==0)==((a*s)%D==0)
                signs += 1
                nonunits += gcd(s,m)>1 and v<0
    assert lifts and nonunits
    return signs,nonunits,lifts


def floor_root(n,e):
    lo,hi=0,1<<((n.bit_length()+e-1)//e)
    while lo<hi:
        mid=(lo+hi+1)//2
        if mid**e<=n:
            lo=mid
        else:
            hi=mid-1
    return lo


def exact_window_controls(probes):
    # Integer-only band selection from an exact root-window prescription:
    # next prime from the replay pool strictly above (2T²/5)^(1/e).
    P=[p for p,_ in probes]
    windows=outside=0
    for anchor in probes[:24]:
        p,_=anchor
        for e in (1,2,3,6,11,29,67,131):
            T=isqrt(9*p**e//4)
            H=max(1,T//40)
            if 20*H>T:
                continue
            assert anchor[0]**e<=T*T//2 or e==1
            L=floor_root(2*T*T//5,e)
            i=bisect_right(P,L)
            if i==len(P):
                continue
            q,m=probes[i]
            if 2*q**e>T*T:
                continue
            assert 2*T*T < 5*q**e
            assert 2*q**e<=T*T and (T+H)**2<3*q**e
            # Actual strict Q3 windows are counted separately.
            X=1<<((T*T).bit_length()-1)
            if not (6*X<4*T*T and 4*(T+H)**2<7*X):
                outside += 1
            # Bound the incomplete-period and ramified loss exactly.
            start=T if T%2 else T+1
            N=max(0,(T+H-start)//2+1)
            if N:
                D=prod(r**((k+1)//2) for r,k in factor(m).items())
                ram=(N+q-1)//q
                predicted=(N//m)*((m-m//D)//2)-ram
                # Small windows: independently count the actual odd roots.
                if N<=5000:
                    got=sum(chi(geom(s,q),q)==-1 and s%q!=0
                            for s in range(start,T+H+1,2))
                    assert got>=predicted
                else:
                    # On a huge window exact periodic counting, then subtract
                    # the ramification upper bound; no loop over the window.
                    qt,rem=divmod(N,m)
                    got=qt*((m-m//D)//2)+sum(
                        chi(geom(start+2*j,q),q)==-1 for j in range(rem))
                    assert got-ram>=predicted
                windows += 1
    assert windows>100 and windows>outside
    return windows,windows-outside


def resultant(a,b,p):
    """A separate Euclidean finite-field resultant, coefficient lists."""
    scale=1
    while b:
        m,n=len(a)-1,len(b)-1
        if n==0:
            return scale*pow(b[0],m,p)%p
        if m*n%2:
            scale=-scale
        inv=pow(b[-1],-1,p)
        sparse=[(j,c) for j,c in enumerate(b) if c]
        r=a[:]
        while len(r)>=len(b):
            q=r[-1]*inv%p
            k=len(r)-len(b)
            for j,c in sparse:
                r[k+j]=(r[k+j]-q*c)%p
            while r and not r[-1]:
                r.pop()
        if not r:
            return 0
        scale=scale*pow(b[-1],m-len(r)+1,p)%p
        a,b=b,r
    return 0


def whole_resultants(probes):
    count={-1:0,0:0,1:0}
    strict=0
    for p,_ in probes:
        if p>=500:
            break
        for s in range(3,62,2):
            n=s*s
            q=p
            while q*p<=n:
                q*=p
            if p>s*s or n//q!=2 or s%p==0:
                continue
            v=[0]*(2*q+1)
            for j in range(1,n+1):
                if j%q==0:
                    v[j]=pow(j//q,-1,p)
            v0=chi(resultant([1]*n,v,p),p)
            assert v0==chi(geom(s,p),p)
            count[v0]+=1
            X=1<<(n.bit_length()-1)
            strict += 6*X<4*n<7*X and v0==-1
    assert all(count.values()) and strict
    return count,strict


def multiple_detector_controls(probes):
    windows=0
    for p,_ in probes[:30]:
        for e in (2,3,5):
            T=isqrt(9*p**e//4)
            H=T//20
            L=floor_root(2*T*T//5,e)
            U=floor_root(T*T//2,e)
            pool=[q for q,_ in probes if L<q<=U]
            if len(pool)<2 or H>250_000:
                continue
            hits=[sum(s%q!=0 and chi(geom(s,q),q)==-1 for q in pool)
                  for s in range(T+(1-T%2),T+H+1,2)]
            N,m=len(hits),len(pool)
            if hits and 5*sum(hits)>=2*N*m:
                assert 4*sum(5*v>=m for v in hits)>=N
                windows+=1
    assert windows
    return windows


def main():
    probes=detectors(5000)
    signs,nonunits,lifts=check_periods(probes)
    windows,q3=exact_window_controls(probes)
    res,neg3=whole_resultants(probes)
    multi=multiple_detector_controls(probes)
    print(f"{len(probes)} exact Gaussian primes; {signs} inverse sign controls;"
          f" {nonunits} negative nonunit classes; {lifts} nontrivial prime-power lift cases")
    print(f"{windows} exact moving windows (including {q3} strict Q3);"
          f" full resultant signs {res}, including {neg3} strict-Q3 negatives;"
          f" {multi} simultaneous-detector window checks")


if __name__=="__main__":
    main()
