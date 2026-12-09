#!/usr/bin/env python3
"""Exact finite-ring checks for selected 31-adic bands. Requires SymPy."""
from sympy import Poly, Symbol, factorint, __version__ as sympy_version
import sys
from itertools import product
P=31
X=Symbol('x')
BANDS=(4,6,7,10,13,19,21)

def ring(f,mod):
    d=len(f)-1
    zero=(0,)*d
    one=(1,)+(0,)*(d-1)
    def red(a):
        a=list(a)+[0]*max(0,d-len(a))
        for i in range(len(a)-1,d-1,-1):
            t=a[i]%mod
            for j in range(d): a[i-d+j]-=t*f[j]
        return tuple(v%mod for v in a[:d])
    def add(a,b): return tuple((u+v)%mod for u,v in zip(a,b))
    def scale(a,c): return tuple(u*c%mod for u in a)
    def mul(a,b):
        c=[0]*(2*d-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b): c[i+j]+=u*v
        return red(c)
    def power(a,k):
        out=one
        while k:
            if k&1: out=mul(out,a)
            a=mul(a,a);k//=2
        return out
    return zero,one,red([0,1]),add,scale,mul,power

def odd_factors(b):
    H=Poly(sum(pow(k,-1,P)*X**k for k in range(1,b+1)),X,modulus=P)
    lc,fs=H.factor_list()
    rebuilt=Poly(lc,X,modulus=P)
    out=[]
    for f,m in fs:
        assert f.is_irreducible
        rebuilt*=f**m
        if f==Poly(X,X,modulus=P):continue
        coeff=tuple(map(int,reversed(f.all_coeffs())))
        z,one,x,add,scale,mul,power=ring(coeff,P)
        d=f.degree();order=P**d-1
        odd=order//(order&-order)
        if power(x,odd)!=one:continue
        for q in factorint(odd):
            while odd%q==0 and power(x,odd//q)==one:odd//=q
        assert power(x,odd)==one
        assert all(power(x,odd//q)!=one for q in factorint(odd))
        if odd>1:out.append((coeff,d,odd,m))
    assert rebuilt==H
    return out

def prefix(base,N,mod,ops):
    z,one,x,add,scale,mul,power=ops
    acc=z;v=one;out=[z]
    for k in range(1,N+1):
        v=mul(v,base)
        if k%P:acc=add(acc,scale(v,pow(k,-1,mod)))
        out.append(acc)
    return out

def orbit_data(b,f,d,h):
    M=P**3; ops=ring(f,M)
    z,one,x,add,scale,mul,power=ops
    # The monic integer lift of f need not be a cyclotomic factor.
    # Raising to p^(2d) lifts the residue root to a Teichmuller root mod p^3.
    t=power(x,P**(2*d));assert power(t,h)==one
    assert all((a-v)%P==0 for a,v in zip(t,x))
    tp=power(t,P);tpp=power(tp,P)
    H=z;v=one
    for k in range(1,b+1):
        v=mul(v,tpp);H=add(H,scale(v,pow(k,-1,M)))
    sec=prefix(tp,b*P+P-1,M,ops)
    first=[add(H,scale(sec[b*P+r],P)) for r in range(P)]
    assert all(all(a%P==0 for a in row) for row in first)
    exceptional=[r for r,row in enumerate(first) if all(a%(P**2)==0 for a in row)]
    high={}
    if exceptional:
        third=prefix(t,(b+1)*P**2-1,M,ops)
        for r in exceptional:
            for e2 in (False,True):
                vals=[]
                for s in range(P):
                    a=add(first[r],scale(third[b*P**2+r*P+s],P**2))
                    if e2:a=add(a,scale(one,P**2))
                    vals.append(3 if a==z else 2) # 3 means >=3
                high[r,e2]=vals
    return exceptional,high

EXPECTED={4:[(1,15)],6:[(1,15)],7:[(1,15)],10:[(3,993)],13:[(3,14895),(3,14895)],19:[(3,14895)],21:[(1,5)]}

def main():
    for b in BANDS:
        factors=odd_factors(b)
        assert sorted((d,h) for f,d,h,m in factors)==EXPECTED[b]
        print('band',b,flush=True)
        for f,d,h,m in factors:
            exc,high=orbit_data(b,f,d,h)
            print(' ',f,'degree/order/multiplicity',d,h,m,'exceptional r',exc,'deep cells',[(r,e2,[i for i,v in enumerate(vals) if v==3]) for (r,e2),vals in high.items()],flush=True)
    print('Python',sys.version.split()[0],'SymPy',sympy_version)
if __name__=='__main__':main()

def char(a,ops):
    z,one,x,add,scale,mul,power=ops
    assert a!=z
    v=power(a,(P**len(a)-1)//2)
    assert v in (one,scale(one,-1))
    return 1 if v==one else -1

def poly_eval(poly,x,ops):
    z,one,_,add,scale,mul,power=ops
    v=z
    for c in map(int,poly.all_coeffs()):v=add(mul(v,x),scale(one,c))
    return v

def band13_character():
    import math
    b=13
    H=Poly(sum(pow(k,-1,P)*X**k for k in range(1,b+1)),X,modulus=P)
    fs=H.factor_list()[1]; assert all(m==1 for _,m in fs)
    common=[f for f,m in fs if f.degree()==3]; C=common[0]*common[1]
    const=1;vary=[];sing=[1]*P
    for f,_ in fs:
        coeff=tuple(map(int,reversed(f.all_coeffs())))
        d=f.degree();ops=ring(coeff,P)
        z,one,x,add,scale,mul,power=ops
        if f==Poly(X,X,modulus=P):
            const*=char(poly_eval(C,x,ops),ops);continue
        xm1=add(x,scale(one,-1))
        if f in common:
            # In G_n/C at a common root, numerator G_n'(alpha) =
            # n/(alpha*(alpha-1)); n appears in six factors total.
            const*=char(mul(mul(x,xm1),poly_eval(C.diff(),x,ops)),ops)
            M=P**2;ops2=ring(coeff,M)
            z2,o2,x2,a2,s2,m2,pw2=ops2
            t=pw2(x2,P**d); tp=pw2(t,P)
            h=z2;v=o2
            for k in range(1,b+1):
                v=m2(v,tp);h=a2(h,s2(v,pow(k,-1,M)))
            sec=prefix(t,b*P+P-1,M,ops2)
            for r in range(P):
                a=a2(h,s2(sec[b*P+r],P));assert all(c%P==0 for c in a)
                sing[r]*=char(tuple(c//P for c in a),ops)
        else:
            const*=char(mul(xm1,poly_eval(C,x,ops)),ops)
            h=P**d-1
            for q in factorint(h):
                while h%q==0 and power(x,h//q)==one:h//=q
            assert h in (960,115440)
            vary.append((h,ops))
    L=math.lcm(*(h for h,_ in vary));n0=4965**2
    residues=sorted({n0*t*t%L for t in range(1,L//math.gcd(L,n0)+1,2)})
    # Noncommon factor norm chars depend only on n mod L; cache each order.
    tabs=[]
    for h,ops in vary:
        z,one,x,add,scale,mul,power=ops
        tabs.append({j:char(add(power(x,j),scale(one,-1)),ops) for j in {r%h for r in residues}})
    signs={r:const*math.prod(tab[r%h] for tab,(h,_) in zip(tabs,vary)) for r in residues}
    print('band13 constant',const,'singular unit chars',sing)
    print('band13 square residue modulus',L,'count',len(residues),'complement positive',sum(v==1 for v in signs.values()),'negative',sum(v==-1 for v in signs.values()))
    # For specified second digit r, character of D is signs[n%L]*sing[r].
    print('band13 first examples')
    for t in (121,123,125):
        n=n0*t*t;q=P
        while P*q<=n:q*=P
        assert n//q==13 and n%P
        r=(n//(q//P))%P
        print(n,r,signs[n%L],sing[r],signs[n%L]*sing[r])
    return const,sing,signs

if __name__=='__main__':band13_character()

def fourth_band21():
    b,r=21,9;M=P**4;t=pow(4,P**3,M);assert pow(t,5,M)==1 and t%P==4
    def pref(base,N):
        v=1;a=0;out=[0]
        for k in range(1,N+1):
            v=v*base%M
            if k%P:a=(a+v*pow(k,-1,M))%M
            out.append(a)
        return out
    h=sum(pow(t,P**3*k,M)*pow(k,-1,M) for k in range(1,b+1))%M
    sec=pref(pow(t,P**2,M),b*P+r)[-1]
    third=pref(pow(t,P,M),b*P**2+r*P+25)
    fourth=pref(t,b*P**3+r*P**2+25*P+P-1)
    expected={(True,6):[1,23,29],(True,25):[30],(False,6):[2,22],(False,25):[1,23,29]}
    for (e3,s),want in expected.items():
        a=h+P*sec+P**2*third[b*P**2+r*P+s]+(P**3 if e3 else 0)
        N=b*P**3+r*P**2+s*P
        vals=[(a+P**3*fourth[N+j])%M for j in range(P)]
        assert all(v%P**3==0 for v in vals)
        assert [j for j,v in enumerate(vals) if v==0]==want
        print('band21 fourth digit',e3,s,want)

def direct_controls():
    # Independently evaluate sparse original normalized coefficients, not the
    # separated harmonic blocks. Use exponent reduction by the exact root order.
    count=0
    for b in BANDS:
        for f,d,h,m in odd_factors(b):
            for r in range(P):
                e=5; q=P**e; lo=b*q+r*(q//P); hi=lo+q//P
                n=lo+((h-lo)% (2*h)) # odd multiple of h
                while n%4!=1 or n%P==0:n+=2*h
                assert lo<=n<hi and n%h==0
                M=P**2;ops=ring(f,M);z,one,x,add,scale,mul,power=ops
                t=power(x,P**d);assert power(t,h)==one
                cache={}
                def xp(k):
                    k%=h
                    if k not in cache:cache[k]=power(t,k)
                    return cache[k]
                a=z;step=P**(e-1)
                for k in range(step,n+1,step):
                    u=k;v=0
                    while u%P==0:u//=P;v+=1
                    a=add(a,scale(xp(k),P**(e-v)*pow(u,-1,M)))
                # Constant p^e vanishes. Direct valuation should be 1 except
                # for b=21,r=9. This does not reuse orbit_data's summation.
                assert all(v%P==0 for v in a)
                assert (a==z)==(b==21 and r==9)
                count+=1
    assert count==248
    print('direct normalized sparse-coefficient checks',count)

if __name__=='__main__':
    fourth_band21()
    direct_controls()
