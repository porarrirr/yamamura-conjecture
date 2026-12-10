#!/usr/bin/env python3
"""Exact monic-remainder replay of the odd-residue valuation projection."""

from argparse import ArgumentParser

from flint import fmpz_mod_poly_ctx, nmod_poly
from sympy import isprime, primerange


def q3(n):
    Q = 1 << (n.bit_length()-1)
    return 6*Q <= 4*n < 7*Q


def scale_for(n,p):
    t=1
    while t*p <= n:
        t*=p
    return t


def pow_sum(x,n,b):
    """(x^n, 1+x+...+x^(n-1)) modulo monic b."""
    if n==1:
        return x%b, x**0
    a,u=pow_sum(x,n//2,b)
    c,v=a*a%b,(1+a)*u%b
    return (c*x%b,(v+c)%b) if n%2 else (c,v)


def leading_mask(n,p):
    t=scale_for(n,p)
    x=nmod_poly([0,1],p)
    H=nmod_poly(([1] if t==1 else []) + [pow(j,-1,p) for j in range(1,n//t+1)],p)
    mask=H.gcd(x.pow_mod(n,H)-1)
    if mask(1)==0:
        mask=mask//(x-1)
    return t,mask


def lift_factor(n,p,b):
    """Lift a single factor of G_n as a monic divisor modulo p²."""
    R=fmpz_mod_poly_ctx(p*p)
    x=R.gen()
    B=R([int(u) for u in b.coeffs()])
    _,g=pow_sum(x,n,B)
    assert all(int(u)%p==0 for u in g.coeffs())
    E=nmod_poly([int(u)//p for u in g.coeffs()],p)
    f=nmod_poly([0,1],p)
    # G'(y)=n*y^(n-1)/(y-1), and y^n=1 in F_p[X]/b.
    U=E*b.derivative()*(f-1)*f*pow(n,-1,p)%b
    lift=B+p*R([int(u) for u in U.coeffs()])
    assert pow_sum(x,n,lift)[1]==0
    return lift,R


def detect_depth_one(n,p,t,b,lift_n=None):
    B,R=lift_factor(n if lift_n is None else lift_n,p,b)
    x=R.gen()
    x0=x
    scale=1
    M=p*p
    if t>1:
        u=t//p
        x0=x.pow_mod(u,B)
        scale=p
    else:
        u=1
    A=R([0])
    for j in range(n//u,0,-1):
        a=pow(j//p,-1,M) if j%p==0 else scale*pow(j,-1,M)
        A=(A+a)*x0%B
    A=(A+t)%B
    assert all(int(u)%p==0 for u in A.coeffs())
    return [int(u)//p for u in A.coeffs()]


def certify(n,p,expected=None):
    assert n%2 and isprime(p) and n%p
    t,mask=leading_mask(n,p)
    c, factors=mask.factor()
    assert c==1 and all(k==1 for _,k in factors)
    records=[]
    for b,k in factors:
        d=detect_depth_one(n,p,t,b)
        records.append((b.degree(),[int(i) for i in b.coeffs()],d))
    odd=sum(d for d,b,u in records if d%2 and u)%2 if all(u for d,b,u in records if d%2) else None
    ans=dict(n=n,p=p,scale=t,records=records,odd=odd)
    if expected is not None:
        assert ans==expected
    return ans


def scan(max_s,max_p):
    trials=mixed=0
    primes=[int(p) for p in primerange(3,max_p+1)]
    for s in range(3,max_s+1,2):
        n=s*s
        if not q3(n):
            continue
        for p in primes:
            if n%p==0:
                continue
            t=scale_for(n,p)
            if n//t<4:
                continue
            trials+=1
            t,m=leading_mask(n,p)
            if m.degree()<3:
                continue
            _,fs=m.factor()
            if not any(b.degree()%2 for b,k in fs) or not any(b.degree()%2==0 for b,k in fs):
                continue
            mixed+=1
            ans=certify(n,p)
            print('mixed',ans,flush=True)
            if ans['odd']:
                print('odd projected witness',trials,mixed,ans,flush=True)
                return
    print('no hit',trials,mixed,flush=True)


def odd_order(b,p):
    from sympy import factorint
    d=p**b.degree()-1
    while d%2==0:
        d//=2
    x=nmod_poly([0,1],p)
    if x.pow_mod(d,b)!=1:
        return None
    for q in factorint(d):
        while d%q==0 and x.pow_mod(d//q,b)==1:
            d//=q
    return d


def template(p,m,deep=False):
    from math import lcm
    from sympy import factorint
    H=nmod_poly([pow(j,-1,p) for j in range(1,m+1)],p)
    x=nmod_poly([0,1],p)
    _,fac=H.factor()
    odd=[]
    even=[]
    for b,k in fac:
        # Keep the order computations in the small groups that are
        # likely to give an elementary, replayable worked example.
        if b.degree()>4:
            continue
        d=odd_order(b,p)
        if d is not None and d>1:
            (odd if b.degree()%2 else even).append(d)
    for d0 in odd:
        for d1 in even:
            D=lcm(d0,d1)
            s0=1
            for q,a in factorint(D).items():
                s0*=q**((a+1)//2)
            n0=s0*s0
            mask=H.gcd(x.pow_mod(n0,H)-1)
            if mask(1)==0:
                mask=mask//(x-1)
            _,gs=mask.factor()
            if sum(b.degree() for b,k in gs if b.degree()%2)%2==0:
                continue
            L=lcm(2,p,*(p**g.degree()-1 for g,k in fac))
            K=lcm(*(g.degree() for g,k in fac),1)
            for a in range(p):
                idx=m*p*p+a*p
                vals=[(b.degree(),[int(v) for v in b.coeffs()],
                       detect_depth_one(idx,p,p*p,b,lift_n=n0))
                      for b,k in gs]
                if any(not u for f,b,u in vals if f%2):
                    continue
                if deep and not any(not u for f,b,u in vals if f%2==0):
                    continue
                return dict(p=p,band=m,next_digit=a,seed=s0,L=L,K=K,rows=vals)
    return None


def find_template(max_p,deep=False,start_p=5):
    trials=0
    for p0 in primerange(start_p,max_p+1):
        p=int(p0)
        for m in range(4,p):
            if (p,m)==(11,5):
                continue
            trials+=1
            result=template(p,m,deep=deep)
            if result:
                print('template',trials,result,flush=True)
                return
    print('no template',trials,flush=True)


def band59_mask():
    """Exact odd-order mask for the leading digit 20."""
    p=59
    x=nmod_poly([0,1],p)
    H=nmod_poly([pow(j,-1,p) for j in range(1,21)],p)
    tags=[
        ([6,1],29), ([22,1],0), ([27,1],0),
        ([41,18,1],435), ([58,25,1],0), ([42,41,1],0),
        ([33,9,5,14,52,30,41,28,41,8,1],0),
    ]
    full=nmod_poly([3],p)
    for b,d in tags:
        V=nmod_poly(b,p)
        full*=V
        f=len(b)-1
        assert x.pow_mod(p**f,V)==x%V
        if not d:
            q=p**f-1
            q//=q&-q
            assert V.gcd(x.pow_mod(q,V)-1).degree()==0
        else:
            assert x.pow_mod(d,V)==1
            assert all(V.gcd(x.pow_mod(d//r,V)-1).degree()==0
                       for r in (3,5,29) if d%r==0)
            if f==2:
                assert pow((18*18-4*41)%p,(p-1)//2,p)==p-1
    assert full==H and H(1)==30
    return H


def band59_digits():
    p,z,M=59,53,59**2
    assert pow(z,29,M)==1 and z%p==53 and z!=1
    v=0
    y=1
    digits=[]
    for j in range(1,21*p):
        y=y*z%M
        w=pow(j//p,-1,M) if j%p==0 else p*pow(j,-1,p)
        v=(v+y*w)%M
        if j>=20*p:
            assert v%p==0 and v!=0
            digits.append(v//p)
    assert len(digits)==59 and digits[0]==22
    return digits


def choose_band59_square(base, ramified, mixed):
    from math import isqrt
    p=59
    step=base*(p if ramified else 1)
    for e in range(2,45):
        low,high=20*p**e,21*p**e-1
        for k in range(low.bit_length()-1,high.bit_length()):
            T=1<<k
            a=max(low,(3*T+1)//2)
            b=min(high,(7*T-1)//4)
            if a>b:
                continue
            lo=(isqrt(a-1)+step)//step
            for s in range(lo|1,isqrt(b)//step+1,2):
                v=step*s
                if (v%435==0)!=mixed or (v%p==0)!=ramified:
                    continue
                return v*v
    raise AssertionError('no phase control')


def verify_band59_sample(n, digits, ramified, mixed):
    p=59
    from math import isqrt
    s=isqrt(n)
    assert s*s==n and q3(n) and s%29==0
    a=0
    N=n
    while N%p==0:
        a+=1
        N//=p
    assert bool(a)==ramified and a%2==0 and (s%435==0)==mixed
    t=scale_for(n,p)
    assert n//t==20 and t//p >= p**a
    d=(n//(t//p))%p
    b=nmod_poly([6,1],p)
    assert detect_depth_one(n,p,t,b,lift_n=N)==[digits[d]]
    if mixed:
        assert N%435==0
        c=nmod_poly([41,18,1],p)
        cb=detect_depth_one(n,p,t,c,lift_n=N)
    else:
        cb=None
    print('band20 sample',s,n,'v_p(n)',a,'digit',d,
          'odd digit',digits[d],'even digit (unused)',cb,flush=True)


def band59():
    band59_mask()
    digits=band59_digits()
    for ramified,mixed in ((False,False),(False,True),(True,True)):
        n=choose_band59_square(435 if mixed else 29, ramified, mixed)
        verify_band59_sample(n,digits,ramified,mixed)
    print('PASS 59 nonzero depth-one digits, exact odd-order mask, three strict-Q3 controls',flush=True)


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--scan',nargs=2,type=int,metavar=('MAX_S','MAX_P'))
    cli.add_argument('--case',nargs=2,type=int,metavar=('N','P'))
    cli.add_argument('--templates',type=int)
    cli.add_argument('--deep',action='store_true')
    cli.add_argument('--start-p',type=int,default=5)
    cli.add_argument('--band59',action='store_true')
    args=cli.parse_args()
    if args.band59:
        band59()
    elif args.templates:
        find_template(args.templates,deep=args.deep,start_p=args.start_p)
    elif args.scan:
        scan(*args.scan)
    elif args.case:
        print(certify(*args.case),flush=True)
    else:
        print(certify(21,41),flush=True)
