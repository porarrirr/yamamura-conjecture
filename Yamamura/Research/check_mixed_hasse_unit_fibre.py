#!/usr/bin/env python3
"""Fixed-coefficient adjacent-conductor collision and upper unit projection."""
from math import lcm
from flint import nmod_poly

q,p,E,b=13,677,116492,649
alpha,beta=533,90
n=q**E


def top(n,p):
    lo,hi=0,1
    while p**hi<=n:
        hi*=2
    while hi-lo>1:
        x=(lo+hi)//2
        if p**x<=n: lo=x
        else: hi=x
    return p**lo,lo


def H(p,b):
    return nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)


def regular(p,b,roots):
    X=nmod_poly([0,1],p)
    R=H(p,b)
    B=R*pow(int(R.leading_coefficient()),-1,p)
    J=nmod_poly([1],p)
    for r in roots:
        J*=X-r
    K=(X-1)*J*B
    M=p*lcm(*(p**f.degree()-1 for f,e in R.factor()[1] if f!=X))
    assert X.pow_mod(M,K//X)==1
    r=n%M+M
    assert R.gcd(X.pow_mod(r,R)-1)==J
    V,rem=divmod(X.pow_mod(r,K)-1,(X-1)*J)
    assert not rem
    return int(B.resultant(V))*pow(int(R.leading_coefficient()),r-1-J.degree(),p)%p


def S(i,w,m):
    x=1
    f=0
    for j in range(1,i+1):
        x=x*w%m
        f=(f+pow(j,-1,m)*x)%m
    return f


def angle(p,b,t,r):
    w=pow(r,p,p*p)
    A=sum(pow(r,j,p) for j in range(b))%p
    y=(S(b,w,p*p)+p*(A*S(p-1,r,p)+pow(r,b,p)*S(t,r,p)))%(p*p)
    assert y%p==0
    return y//p


def bit(r,p):
    assert r%p
    return int(pow(r,(p-1)//2,p)==p-1)


def U(a):
    return (1-pow(beta,a,p))*pow(1-beta,-1,p)%p


def aggregate_controls():
    q=7
    units=lambda d: {a*a%d for a in range(1,d) if a%q}
    H1,H2=units(q),units(q*q)
    cases=0
    for p in (197,491):
        z=next(x for x in range(2,p) if pow(x,q*q,p)==1 and pow(x,q,p)!=1)
        z1=pow(z,q,p)
        vals={}
        for root in range(1,q*q):
            if root%q==0:
                r=pow(z,root,p)
                a_set=H1
                label=(root//q not in H1)
            else:
                r=pow(z,root,p)
                a_set=H2
                label=(root%q not in H1)
            chi=bit(1-r,p)
            grouped=sum(bit((1-pow(r,a,p))*pow(1-r,-1,p),p) for a in a_set)%2
            vals[root]=(chi,grouped,label)
        for i in range(q,q*q,q):
            for j in range(1,q*q):
                if j%q==0: continue
                a,x,l=vals[i]
                b,y,m=vals[j]
                assert (a+b)%2==(x+y+bit(-1,p)*(l+m))%2
                cases+=1
    assert cases==504
    print("504 exact split-field checks of the aggregate label correction")


if __name__=="__main__":
    aggregate_controls()
    N=1<<(n.bit_length()-1)
    assert 6*N<4*n<7*N
    P,nu=top(n,p)
    assert nu==45843 and n//P==b and n//(P//p)%p==418
    t=418
    X=nmod_poly([0,1],p)
    W=H(p,b)
    assert (p-1)%q**2==0 and (p-1)%q**3
    assert q**3>b
    assert W.gcd(X.pow_mod(q**4,W)-1)==(X-alpha)*(X-beta)
    assert alpha!=1 and pow(alpha,q,p)==1 and pow(beta,q,p)!=1 and pow(beta,q*q,p)==1
    assert (angle(p,b,t,alpha),angle(p,b,t,beta))==(504,309)
    assert regular(p,b,(alpha,beta))==179
    assert 179*504*309%p==592 and not bit(592,p)
    assert bit(-504*309,p)==1 and bit((1-alpha)*(1-beta),p)==1
    assert pow(beta,5*q,p)==alpha
    fibre=[U(5+j*q) for j in range(q)]
    assert [bit(v,p) for v in fibre]==[0,1,1,1,0,0,1,1,1,1,0,0,0]
    prod=1
    for v in fibre:
        prod=prod*v%p
    assert prod==(1-alpha)*pow(1-beta,-q,p)%p
    # The full primitive component of order 39, not just the fibre bit.
    assert len({pow(2,j,169) for j in range(156)})==156
    row=[sum(bit(U(s*pow(2,4*j,169)),p) for s in (1,99))%2 for j in range(39)]
    assert ''.join(map(str,row))=='011000100100010100010111011010010111010'
    T=nmod_poly([0,1],2)
    F39=(T**26+T**13+1)//(T*T+T+1)
    residual=nmod_poly(row,2)%F39
    assert residual==sum(T**j for j in (23,22,21,20,16,15,13,10,6,4,2,0))
    P,nu=top(n,17)
    assert n//P==13
    assert regular(17,13,())==12 and bit(12,17)
    print("13^116492: square (-,+) at 677 with one odd orbit per packet; upper fibre bit 1")
    print("Nonzero primitive Phi_39 projection and independent nonsquare unit 12 at 17")
