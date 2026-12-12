#!/usr/bin/env python3
"""Fold real stationary profiles and replay two original-coefficient anchors."""
from math import prod
from flint import nmod_poly


def chi(v,p):
    assert v%p
    return -1 if pow(v,(p-1)//2,p)==p-1 else 1


def dickson(s,t,p):
    # Returns z**s+z**(-s) when t=z+z**(-1).
    a,b=2,t
    for _ in range(s):
        a,b=b,(t*b-a)%p
    return a%p


def angle(n,p,P,e,b,t,r):
    M=p*p
    w=pow(r,p,M)
    def S(k,m):
        return sum(pow(w,j,m)*pow(j,-1,m) for j in range(1,k+1))%m
    val=(S(b,M)+p*(sum(pow(r,j,p) for j in range(b))*S(p-1,p)
                   +pow(r,b,p)*S(t,p)+(e==1)))%M
    assert val%p==0 and val
    return val//p


def check(s,p,root_lower,roots_upper,want_angles):
    n=s*s
    N=1<<(n.bit_length()-1)
    assert 6*N<4*n<7*N
    e,P=1,p
    while P*p<=n:P*=p;e+=1
    b,t=n//P,n//(P//p)%p
    X=nmod_poly([0,1],p)
    Hb=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    U=prod((X-r for r in roots_upper),start=nmod_poly([1],p))
    L=X-root_lower
    J=U*L
    assert Hb.gcd(X.pow_mod(n,Hb)-1)==J
    assert Hb.gcd(X.pow_mod(s,Hb)-1)==L
    roots=[root_lower,*roots_upper]
    angles=[angle(n,p,P,e,b,t,r) for r in roots]
    assert angles==want_angles
    x=(root_lower+pow(root_lower,-1,p))%p
    ys=[(r+pow(r,-1,p))%p for r in roots_upper]
    assert all(dickson(s,y,p)==x for y in ys)
    # The real test Y at the lower lift has norm x; each removed
    # upper root contributes its own quadratic character.
    probe=1 if s==5 else 0
    word=chi((x-dickson(s,probe,p))*prod(y-probe for y in ys),p)
    assert s-len(ys)>=4 and word==-1

    c=int(Hb.leading_coefficient())
    B=Hb*pow(c,-1,p)
    K=(X-1)*J*B
    Q,rem=divmod(X.pow_mod(n,K)-1,(X-1)*J)
    assert not rem
    reg=int(B.resultant(Q))*pow(c,n-1-J.degree(),p)%p
    total=reg*prod(angles)%p
    print(f"n={n}, p={p}, folded degree={s-len(ys)}, v_norm={len(roots)}, "
          f"unit={total}, real linear probe={word}")
    return total


if __name__=="__main__":
    check(5,11,9,(),[5])
    assert check(3579,19,7,(17,),[4,18])==4
