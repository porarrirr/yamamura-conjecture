#!/usr/bin/env python3
"""Finite exact certificate for Q3 reciprocal-ratio separation modulo 32.

The low digit says (x+1)^3=(y+1)^3 for the traces. A distinct
trace pair is thus y=omega*(x+1)+1. Eliminate the second Witt
digit by two quadratics over GF(4), then lift all candidates.
"""
from math import prod
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from sympy import factorint,n_order


F=fq_default_ctx(2,2)
P=fq_default_poly_ctx(F)
x=P([0,1]);omega=F.gen()
assert omega**2+omega+1==0 and omega!=1


def verify_laurent_expansion(top):
    # Check both the mod-16 quotient and the two Witt digit
    # expressions in an ordinary Laurent polynomial ring.
    from collections import defaultdict
    def add(*rows):
        out=defaultdict(int)
        for row in rows:
            for k,c in row.items():out[k]+=c
        return dict(out)
    def mul(a,b):
        out=defaultdict(int)
        for i,r in a.items():
            for j,s in b.items():out[i+j]+=r*s
        return dict(out)
    def scale(a,c):
        return {i:c*v for i,v in a.items()}
    E={}
    for j in range(1,13+top):
        k=j;d=8
        while k%2==0:k//=2;d//=2
        E[j-8]=d*pow(k,-1,16)%16
    F={6:1,-6:-1,-4:1,4:-1}
    G={l:1 for j in ([7,10,8]+([] if top else [5])) for l in (j,-j)}
    diff=add({-i:c for i,c in E.items()},
             scale(mul(E,add({0:1},scale(F,4),scale(G,8))),-1))
    assert all(c%16==0 for c in diff.values())
    W=add(F,scale(G,2))
    digit=add({2*i:c for i,c in W.items()},scale(mul(W,W),-1))
    assert all(c%2==0 for c in digit.values())
    K={-6:1,4:1}
    K.update({j:1 for i in ([1,7,8,10]+([5] if top else [])) for j in (i,-i)})
    keys={j for j in digit}|{2*j for j in K}
    assert all((digit.get(j,0)//2)%2 == (K.get(j//2,0) if j%2==0 else 0)
               for j in keys)


def residue_coeff(k):
    """t^k = a(x)*t+b(x) mod t^2+x*t+1 over F_2."""
    if not k:return P([]),P([1])
    if k>0:
        a,b=P([1]),P([])
        for _ in range(k-1):a,b=a*x+b,a
    else:
        a,b=P([1]),x
        for _ in range(-k-1):a,b=b,a+b*x
    return a,b


def witt_polynomials(top):
    exponents=[-6,4]+[s*k for k in ([1,7,8,10]+([5] if top else [])) for s in [-1,1]]
    a,b=P([]),P([])
    for k in exponents:
        aa,bb=residue_coeff(k);a+=aa;b+=bb
    assert a==x**5+x**3+x
    assert b==(x**10+x**8+x**7+x**4+(x**3+x if top else x**5))
    return a,b


def split_cells(top):
    a,b=witt_polynomials(top)
    A=x*a;B=b*b+x*a*b+a*a
    y=omega*x+omega+1
    U=A+A.compose(y);V=B+B.compose(y)
    R=V*V+A*U*V+B*U*U
    lead,fac=R.factor()
    assert prod((f**e for f,e in fac),start=P([lead]))==R
    assert R.degree()==40
    assert sorted(f.degree() for f,_ in fac)==([1,2,2,15] if top else [1,7,11])
    for H,_ in fac:
        d=H.degree()
        # Independent finite-field irreducibility certificate.
        assert x.pow_mod(4**d,H)==x%H
        for l in factorint(d):
            assert (x.pow_mod(4**(d//int(l)),H)-x).gcd(H).degree()==0
        if d==1:
            assert H==x+1  # Same trace after the cubic substitution.
            continue
        C=fq_default_ctx(2,4*d);Q=fq_default_poly_ctx(C)
        T=2**(4*d)-1
        z=C.gen()**(T//3)
        assert z*z+z+1==0 and z!=1
        def cv(c):
            a=list(c.to_list())+[0,0]
            return C(int(a[0]))+int(a[1])*z
        def cp(f):
            return Q([cv(c) for c in f.coeffs()])
        hp=cp(H);a1,b1=cp(a),cp(b)
        roots=[u for u,k in hp.roots() if k==1]
        assert len(roots)==d and all(hp(u)==0 for u in roots)
        for tau in roots:
            sigma=z*(tau+1)+1
            assert tau!=sigma and tau!=0 and sigma!=0
            us=Q([1,tau,1]).roots()
            vs=Q([1,sigma,1]).roots()
            assert len(us)==len(vs)==2
            for t,k in us:
                assert k==1 and t*t+tau*t+1==0
                for v,j in vs:
                    assert j==1 and v*v+sigma*v+1==0
                    if a1(tau)*t+b1(tau)==a1(sigma)*v+b1(sigma):
                        yield C,4*d,t,v


def ring32(C,f):
    R=fmpz_mod_poly_ctx(32)
    modulus=R([int(x) for x in C.modulus().coeffs()])
    order=2**f-1
    def teich(t):
        z=R([int(c) for c in t.to_list()]).pow_mod(2**(f*((5+f-1)//f)),modulus)
        assert z.pow_mod(order,modulus)==1
        residues=list(t.to_list())+[0]*f
        assert all(int(z[i])%2==int(residues[i]) for i in range(f))
        return z
    def normalized(t,K):
        E=R([0]);F=R([0])
        for j in range(1,K+1):
            v=j;c=16
            while v%2==0:v//=2;c//=2
            c=c*pow(v,-1,32)%32
            E=(E+c*t.pow_mod((j-16)%order,modulus))%modulus
            F=(F+c*t.pow_mod((16-j)%order,modulus))%modulus
        H=1-E
        Ei=R([1])
        for j in range(1,5):Ei=(Ei+H.pow_mod(j,modulus))%modulus
        assert E*Ei%modulus==1
        return F*Ei%modulus
    return modulus,order,teich,normalized


def certificate():
    for top in (0,1):
        verify_laurent_expansion(top)
        a,b=witt_polynomials(top)
        C=fq_default_ctx(2,4);Q=fq_default_poly_ctx(C);z=C.gen()**5
        def cv(c):return C(int(c.to_list()[0]) if c.to_list() else 0)
        a1=Q([cv(c) for c in a.coeffs()]);b1=Q([cv(c) for c in b.coeffs()])
        for tau in (z,z+1):
            ts=Q([1,tau,1]).roots()
            assert len(ts)==2 and all(a1(tau)*t+b1(tau)==tau for t,_ in ts)
        count=0
        for C,f,t,u in split_cells(top):
            count+=1
            modulus,_,teich,norm=ring32(C,f)
            # The mod-16 variable uses M/8, the mod-32 one M/16.
            a0=teich(t**(2**(f-1)));b0=teich(u**(2**(f-1)))
            for K in (24+2*top,25+2*top):
                z1,z2=norm(a0,K),norm(b0,K)
                assert all((int(z1[i])-int(z2[i]))%16==0 for i in range(f))
                assert z1!=z2
        assert count==(38 if top else 36)
        print("profile",top,"distinct-trace candidates excluded",count,flush=True)


def actual_ratio_check(n):
    M=1<<(n.bit_length()-1);k=M.bit_length()-1
    assert M>=32 and 6*M<=4*n<7*M
    f=int(n_order(2,n));C=fq_default_ctx(2,f)
    order=2**f-1
    z=C.gen()**(order//n)
    assert int(n_order(2,n))==f
    assert z**n==1 and all(z**(n//int(p))!=1 for p in factorint(n))
    modulus,D,teich,norm=ring32(C,f)
    zz=teich(z)
    K=16*n//M
    seen=set()
    for j in range(1,n):
        t=zz.pow_mod((M//16)*j,modulus)
        r=norm(t,K)*zz.pow_mod(((1-2*M)*j)%D,modulus)%modulus
        a=tuple(int(r[i]) for i in range(f))
        assert a not in seen
        seen.add(a)
    print("actual direct ratio separation",n,f,gcd(n,2*M-1),flush=True)


if __name__=="__main__":
    from math import gcd
    certificate()
    for n in (49,195,441):
        actual_ratio_check(n)
