#!/usr/bin/env python3
"""Complete character-relevant lower audit for the opposite tame axis."""
from argparse import ArgumentParser
from math import gcd, isqrt
from time import monotonic

from flint import nmod_poly


def tame(n, p):
    while n % p == 0:
        n //= p
    return n


def band(n, p):
    e, q = 1, p
    while q * p <= n:
        q *= p
        e += 1
    return e, n // q


def prime_sieve(L):
    A = bytearray(b"\x01") * (L + 1)
    A[:2] = b"\x00\x00"
    for r in range(2, isqrt(L) + 1):
        if A[r]:
            A[r*r::r] = b"\x00" * ((L-r*r)//r+1)
    return A


def geometric_mod(x, n, f):
    """Return x^n and the n-term geometric sum, both modulo f."""
    p = f.modulus()
    if n == 0:
        return nmod_poly([1], p), nmod_poly([], p)
    y, s = geometric_mod(x, n//2, f)
    ss = ((1+y)*s) % f
    yy = (y*y) % f
    if n % 2:
        return (yy*x) % f, (ss+yy) % f
    return yy, ss


def leading_support(p, b, m, by_conductor=False):
    X = nmod_poly([0, 1], p)
    if by_conductor:
        # Independent: reduce the coefficient tail directly modulo S_m.
        # This method is intended for small m, e.g. m=49.
        a = [0]*m
        for j in range(b):
            k = j % m
            a[k] = (a[k]+pow(j+1,-1,p)) % p
        a = [(v-a[-1]) % p for v in a[:-1]]
        return nmod_poly(a, p).gcd(nmod_poly([1]*m,p))
    if b == 2:
        # The sole root is -2, and p is neither 2 nor 3 here.
        return nmod_poly([2,1] if pow(-2,m,p)==1 else [1],p)
    K = nmod_poly([pow(i,-1,p) for i in range(1,b+1)],p)
    G = K.gcd(X.pow_mod(m,K)-1)
    if G.degree() and G(1)==0:
        G//=X-1
    return G


def unstripped_char(n, axis, m):
    """Legendre sign of the normalized product at the cut prime."""
    e,b=band(n,axis)
    if b==1:
        return 1,(e,b)
    X=nmod_poly([0,1],axis)
    # Scale to MONIC before reducing S_m, with a square scalar effect.
    H=nmod_poly([b*pow(i,-1,axis) for i in range(1,b+1)],axis)
    _,C=geometric_mod(X,m,H)
    val=int(H.resultant(C))
    assert val != 0, "This checker requires an unramified-tame unit at the cut prime."
    q=pow(val,(axis-1)//2,axis)
    assert q in (1,axis-1)
    return (-1 if q!=1 else 1),(e,b)


def enumerate_support(n, axis, other, by_conductor=False):
    m=tame(n,axis)
    assert m>1 and tame(m,other)==1
    assert gcd(m,axis)==1
    if by_conductor:
        assert m<=49
    sieve=prime_sieve(n//2)
    eligible=seen=0
    result=[]
    # 2 is always a leading-digit-one prime. Larger primes > n/2 are
    # also leading digit one and cannot be supporting primes.
    for p in range(3,len(sieve),2):
        if not sieve[p] or p==axis or pow(p,(axis-1)//2,axis)!=axis-1:
            continue
        if p==other:
            # If the other prime is a nonresidue, its complete tame-axis
            # root set reduces to the identity, not to distinct tame roots.
            _,b=band(n,p)
            assert sum(pow(k,-1,p) for k in range(1,b+1))%p
            continue
        eligible+=1
        if pow(p,(other-1)//2,other)!=1:
            # All nonidentity Frobenius degrees are even.
            continue
        seen+=1
        e,b=band(n,p)
        if b<=1:
            continue
        G=leading_support(p,b,m,by_conductor)
        if G.degree():
            result.append((p,e,b,tuple(map(int,G.coeffs()))))
    return result,(eligible,seen)


def horner_units(k, p, x, mod):
    """Sum x^i/i for 1 <= i <= k coprime to p."""
    v=0
    for i in range(k,0,-1):
        v=(v*x+(pow(i,-1,mod) if i%p else 0))%mod
    return v*x%mod


def scalar_digits(n,p,e,d,x,k):
    """Evaluate p^e F_n at one lifted nonidentity tame root, modulo p^k."""
    mod=p**k
    assert pow(x,d,mod)==1 and x%p!=1
    ans=p**e
    for v in range(max(0,e-k+1),e+1):
        shift=p**v
        h=p**(k-e+v)
        t=n//shift
        start=pow(x,shift,h)
        blocks,tail=divmod(t,h)
        ratio=pow(start,h,h)
        geom=(pow(ratio,blocks,h)-1)*pow(ratio-1,-1,h)%h
        whole=horner_units(h,p,start,h) if blocks else 0
        end=horner_units(tail,p,start,h)
        ans+=p**(e-v)*(geom*whole+pow(ratio,blocks,h)*end)
    return ans%mod


def folded_digits(n,p,e,m,k):
    """Independent polynomial implementation: repeat coefficient blocks."""
    mod=p**k
    F=[0]*m
    F[0]=p**e
    for v in range(max(0,e-k+1),e+1):
        shift=p**v
        h=p**(k-e+v)
        t=n//shift
        a,r=divmod(t,h)
        whole=[0]*m
        tail=[0]*m
        for j in range(1,h+1 if a else r+1):
            if j%p==0:
                continue
            c=pow(j,-1,h)
            slot=j*shift%m
            whole[slot]=(whole[slot]+c)%h
            if j<=r:
                tail[slot]=(tail[slot]+c)%h
        w=h*shift%m
        scale=p**(e-v)
        # Complete cycles contribute the same sum in every coordinate.
        common=(a//m)*sum(whole)%h
        end=w*a%m
        stub=a%m
        # Cyclic sliding window along the step w. gcd(w,m)=1.
        u=sum(whole[(-j*w)%m] for j in range(stub))%h
        for j in range(m):
            loc=j*w%m
            F[loc]=(F[loc]+scale*(common+u+tail[(loc-end)%m]))%mod
            u=(u+whole[(loc+w)%m]-whole[(loc+w-stub*w)%m])%h
    return F


def eval_folded(f,x,mod):
    v=0
    for a in reversed(f):
        v=(v*x+a)%mod
    return v


def actual_small_valuations(n,axis,m,support,independent):
    total=0
    records=[]
    for p,e,b,W in support:
        G=nmod_poly(list(W),p)
        roots=G.roots()
        assert len(roots)==G.degree() and all(mul==1 for z,mul in roots), (
            "Requires split residual support; nonsplit needs an extra certificate.",p,G)
        for z,mul in sorted(roots,key=lambda item:int(item[0])):
            y=int(z)
            d=m
            other=next(k for k in (3,7) if m%k==0)
            while pow(y,d//other,p)==1:
                d//=other
            assert d>1 and pow(y,d,p)==1
            for k in range(2,5):
                mod=p**k
                x=pow(y,p**(k-1),mod)
                assert x%p==y and pow(x,d,mod)==1
                val=scalar_digits(n,p,e,d,x,k)
                assert val%p==0
                if independent:
                    F=folded_digits(n,p,e,m,k)
                    assert eval_folded(F,x,mod)==val
                if val:
                    v=0
                    u=val
                    while u%p==0:
                        u//=p
                        v+=1
                    total+=v
                    records.append((p,e,b,d,y,x,k,val,v))
                    break
            else:
                raise AssertionError(("unresolved depth exceeds certificate",p,y))
    return total,records


def run(s,axis,other,independent=False):
    n=s*s
    m=tame(n,axis)
    raw,eb=unstripped_char(n,axis,m)
    support,counts=enumerate_support(n,axis,other)
    if independent:
        check=enumerate_support(n,axis,other,True)
        assert check==(support,counts)
    val,records=actual_small_valuations(n,axis,m,support,independent)
    up=raw*(-1)**val
    print(f"s={s}, n={n}, axis={axis}, tame={m}, axis e,b={eb}, "
          f"eligible={counts[0]}, odd-degree sieve={counts[1]}")
    print("complete critical support:",support)
    print("lift records [p,e,b,d,y,x,k,value,v]:",records)
    print("whole/upper character:",raw,up)
    return raw,up,records


def recurrence_boundary(n,records):
    """The vanished normalized constant and an optional endpoint deletion
    do not change valuation one at our anchor supported roots."""
    out=[]
    for p,e,b,d,y,x,k,val,v in records:
        assert d>1 and n%d==0 and p%d==1
        assert v==1 and k==2
        if e==1:
            q=val//p-1
            left=(q-pow(n,-1,p))%p
            right=q%p
            assert left and right
            out.append((p,left,right))
        else:
            assert n%p and n % p**(e-1) != 0
    return out


def main():
    ap=ArgumentParser()
    ap.add_argument("--controls",action="store_true")
    ap.add_argument("--7203",dest="large",action="store_true")
    args=ap.parse_args()
    base=1<<((5103**2).bit_length()-1)
    assert 6*base<=4*5103**2<7*base
    a=run(5103,3,7,True)
    assert a==(1,-1,[(11789,1,2208,7,1829,83845197,2,14441525,1)])
    assert recurrence_boundary(5103**2,a[2])==[(11789,10084,1224)]
    k2=1<<((7203**2).bit_length()-1)
    assert 6*k2<=4*7203**2<7*k2
    b=run(7203,7,3,True)
    assert b==(1,-1,[(199,3,6,9,58,34286,2,16517,1),
                    (1439107,1,36,3,905709,215377659329,2,1640547441432,1),
                    (8094673,1,6,9,7744183,37298917212465,2,24960037520922,1)])
    assert recurrence_boundary(7203**2,b[2])==[(1439107,542443,1139975),(8094673,5069311,3083513)]
    if args.controls:
        assert run(21,3,7,True)==(1,1,[])
        assert run(21,7,3,True)==(1,-1,[(103,1,4,3,46,3445,2,4841,1)])
        assert run(1323,3,7)==(1,1,[(16703,1,104,7,9131,162896787,2,261268326,1),
                                  (18719,1,93,49,765,136406118,2,284622395,1)])
    if args.large:
        assert run(7203,3,7)==(1,1,[(113,3,35,7,106,6434,2,8023,1),
                    (3294173,1,15,823543,52420,6893834479748,2,6917651298118,1),
                    (3294173,1,15,823543,416410,8585148910436,2,10676424575519,1),
                    (12581339,1,4,49,10919720,156518095842525,2,138175423679891,1)])


if __name__=="__main__":
    main()
