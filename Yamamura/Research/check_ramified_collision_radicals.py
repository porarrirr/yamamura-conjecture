#!/usr/bin/env python3
"""Exact tame and degree-prime collision profiles at 231² and 237²."""
from flint import nmod_poly as F
from math import isqrt
from argparse import ArgumentParser
from multiprocessing import Pool
from math import gcd
from flint import nmod_mat

def q3(n):
    m=1<<(n.bit_length()-1)
    return 6*m<4*n<7*m

def powers(n,p):
    e,P=0,1
    while P*p<=n:e,P=e+1,P*p
    return e,P

def primes_to(n):
    f=bytearray(b'\1')*(n+1);f[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if f[p]:f[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [i for i,b in enumerate(f) if b]

def chi(a,p):
    a=int(a)%p
    assert a
    r=pow(a,(p-1)//2,p)
    assert r in (1,p-1)
    return 1 if r==1 else -1

def valunit(a,p):
    a=int(a)
    assert a
    e=0
    while a%p==0:a//=p;e+=1
    return e,a%p

def group_depth(n,p,e,g,prec):
    mod=p**prec
    P=p**e
    H=F([int(c) for c in g],mod)
    X=F([0,1],mod)
    z=X.pow_mod(p**(g.degree()*(prec-1)),H)
    val=F([P%mod],mod)
    for j in range(max(0,e-prec+1),e+1):
        q=p**j
        step=z.pow_mod(q,H)
        r=F([1],mod)
        for i in range(1,n//q+1):
            r=r*step%H
            if i%p:
                val=(val+r*(p**(e-j)*pow(i,-1,mod)))%H
    if val.is_zero():return None
    d=min(valunit(c,p)[0] for c in val if c)
    assert d>=1
    u=F([int(c)//p**d for c in val],p)
    return d,int(g.resultant(u))

def collision(n,p):
    e,P=powers(n,p)
    b=n//P
    if e==0:
        # only used at explicitly requested final rows above the degree
        H=F([1]+[pow(i,-1,p) for i in range(1,b+1)],p)
    elif b<3:
        return
    else:
        H=F([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
    X=F([0,1],p)
    g=H.gcd(X.pow_mod(n,H)-1)
    if not g(1):g=g//(X-1)
    if g.degree()<2:return
    div=(X-1)*g
    Q,R=divmod(X.pow_mod(n,H*div)-1,div)
    assert R.is_zero()
    extra=n-div.degree()-Q.degree()
    reg=int(Q.resultant(H))*pow(int(H.leading_coefficient()),extra,p)*pow(-1,H.degree()*extra,p)%p
    assert reg
    depths=[];odd_poly=F([1],p);odd_unit=1;v=0;u=reg
    for g1,_ in g.factor()[1]:
        for prec in (2,3,4):
            if p**prec>=2**63:return ("unresolved",str(g),depths)
            x=group_depth(n,p,e,g1,prec)
            if x is not None:break
        if x is None:return ("unresolved",str(g),depths)
        d,z=x
        depths.append((str(g1),d,z))
        v+=d*g1.degree()
        u=u*z%p
        if d%2:
            odd_poly*=g1
            odd_unit=odd_unit*z%p
    r=odd_poly.degree()
    ds=int(odd_poly.resultant(odd_poly.derivative()))*(-1)**(r*(r-1)//2) if r else 1
    a=chi((-1)**(r*(r-1)//2)*pow(u,r,p)*odd_unit*ds,p)
    ab=a,a*chi(odd_poly(1),p)
    sq=v%2==0 and chi(u,p)==1
    return (sq,ab,v,u,depths)


def degree_prime(n,p):
    m=n
    a=0
    while m%p==0:
        m//=p
        a+=1
    assert a>=2
    e,P=powers(n,p)
    X=F([0,1],p)
    H=F([0]+[pow(k,-1,p) for k in range(1,n//P+1)],p)
    contact=H.gcd(X.pow_mod(m,H)-1)
    identity=not contact(1)
    geom=contact.degree()
    full=p**a*geom
    # Order here is U, V (multipliers (1-X)^2, 1-X).
    coranks=(full+(0 if identity else 2)-1,full+(0 if identity else 1)-1)
    # These cases have at most the identity contact; the unramified
    # trace core then has unit weights at all nonidentity roots.
    assert geom==int(identity)
    div=X-1
    Q,rem=divmod(X.pow_mod(m,H*div)-1,div)
    assert rem.is_zero()
    extra=m-1-Q.degree()
    norm=int(Q.resultant(H))*pow(int(H.leading_coefficient()),extra,p)*pow(-1,H.degree()*extra,p)%p
    assert norm
    if identity:
        # Check the bound of #837 for the pure fibre.
        h=e-a+1
        mod=p**(h+1)
        val=P%mod
        for j in range(max(0,e-h),e+1):
            Q=p**j
            val=(val+p**(e-j)*sum(pow(i,-1,mod) for i in range(1,n//Q+1) if i%p))%mod
        d=valunit(val,p)[0]
        assert 1<=d<=h
    else:
        d=0
    return geom,coranks,d,norm,chi(norm,p)==1,(1,1)


def ranks_small(n,p,A):
    # Direct finite cyclic Gram submatrix test independent of the radical proof.
    X=F([0,1],p)
    f=X**n-1
    ranks=[]
    for k in (2,1):
        c=(A*(1-X)**k)%f
        mat=nmod_mat([[int(c[(-i-j)%n]) for j in range(n-1)] for i in range(n-1)],p)
        ranks.append(n-1-mat.rank())
    return tuple(ranks)


def verify_rank_controls():
    assert ranks_small(25,5,F([1],5))==(1,0)
    assert ranks_small(225,3,F([0,1,2],3)**81)==(8,8)
    assert ranks_small(441,7,F([-2,1],7)**343)==(50,49)


def census(n):
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    num=0
    degrows={}
    rows={}
    for p in primes_to(n):
        if p==2:continue
        num+=1
        if n%p==0:
            degrows[p]=degree_prime(n,p)
        elif (c:=collision(n,p)) is not None:
            rows[p]=c
    print("low census",n,num,"degree primes",degrows,"tame colliders",rows,flush=True)
    return num,degrows,rows


def outside237():
    n,p=56169,11
    e,P=powers(n,p)
    X=F([0,1],p)
    H=F([0]+[pow(k,-1,p) for k in range(1,n//P+1)],p)
    div=X-1
    Q,R=divmod(X.pow_mod(n,H*div)-1,div)
    assert R.is_zero() and Q.gcd(H).degree()==0
    extra=n-1-Q.degree()
    U=int(Q.resultant(H))*pow(int(H.leading_coefficient()),extra,p)*pow(-1,H.degree()*extra,p)%p
    assert U==2 and chi(U,p)==-1
    print("237² noncollision angular unit",p,U,flush=True)


def high_one(row):
    n,p,future=row
    inv=[int(not future),1]+[0]*(n-1)
    for i in range(2,n+1):
        inv[i]=(p-(p//i)*inv[p%i])%p
    X=F([0,1],p)
    g=F(inv,p).gcd(X**n-1)
    if g(1)==0:g=g//(X-1)
    return n,p,future,str(g) if g.degree()>=2 else None


def high(bound,workers):
    ps=primes_to(bound)
    todo=[(n,p,future) for n,future in ((53361,False),(56169,False),(53361,True))
          for p in ps if p>n]
    counts={}
    rows=[]
    with Pool(workers) as pool:
        for n,p,future,c in pool.imap_unordered(high_one,todo,chunksize=4):
            key=n,future
            counts[key]=counts.get(key,0)+1
            if c:rows.append((n,p,future,c))
    print("high census",bound,counts,sorted(rows),flush=True)
    return counts,rows


if __name__=="__main__":
    parser=ArgumentParser(__doc__)
    parser.add_argument("--high",type=int)
    parser.add_argument("--workers",type=int,default=6)
    args=parser.parse_args()
    verify_rank_controls()
    a,b,c=census(53361)
    assert set(c)=={43} and c[43][:4]==(True,(-1,1),2,36)
    assert b=={3:(1,(8,8),1,1,True,(1,1)),
               7:(0,(1,0),0,5,False,(1,1)),
               11:(1,(120,120),1,1,True,(1,1))}
    d,f,g=census(56169)
    assert set(g)=={1423} and g[1423][:4]==(True,(-1,1),2,1141)
    assert f=={3:(1,(8,8),1,1,True,(1,1)),
               79:(0,(1,0),0,62,True,(1,1))}
    outside237()
    if args.high:
        counts,rows=high(args.high,args.workers)
        if args.high==100000:
            assert counts=={(53361,False):4150,(56169,False):3894,(53361,True):4150}
            assert not rows
