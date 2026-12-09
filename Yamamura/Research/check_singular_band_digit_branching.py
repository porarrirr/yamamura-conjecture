from collections import Counter
from math import isqrt
from sympy import primerange, Poly, Symbol, resultant

def bound(p):
    return min((p+1)//2, min(1+h*(h-1)//2+(p-1)//(h+1) for h in range(1,p)))

def partial(p,a):
    vals=[0]; power=1
    for j in range(1,p):
        power=power*a%p
        vals.append((vals[-1]+power*pow(j,-1,p))%p)
    return vals

def normalized_term(p,k,z,j):
    v=0; u=j
    while u%p==0: u//=p; v+=1
    if v>=k: raise ValueError('unexpected denominator')
    mod=p**k
    return p**(k-1-v)*pow(z,j,mod)*pow(u,-1,mod)%mod

def prefix_values(p,k):
    mod=p**k; z=pow(-2,p**(k-1),mod); start=2*p**(k-1); end=3*p**(k-1)
    s=0; out={}
    for j in range(1,end):
        s=(s+normalized_term(p,k,z,j))%mod
        if j>=start: out[j]=s
    return out

def scaled_coefficients(n,p,e,k):
    mod=p**k; coeff=[p**e%mod]
    for j in range(1,n+1):
        u=j;v=0
        while u%p==0:u//=p;v+=1
        coeff.append(p**(e-v)*pow(u,-1,mod)%mod)
    return coeff

def eval_poly(coeff,z,mod):
    s=0
    for c in reversed(coeff):s=(s*z+c)%mod
    return s

def vunit(x,p,k):
    if not x:return (k,0)
    v=0
    while x%p==0:x//=p;v+=1
    return v,x%p

def main():
    nc=nd=0; maxratio=(0,None)
    for p in primerange(5,2001):
        vals=partial(p,p-2); b=bound(p); cnt=Counter(vals)
        assert max(cnt.values())<=b
        nc+=p
        ratio=max(cnt.values())/b
        if ratio>maxratio[0]:maxratio=(ratio,p)
        if p<100:
            for a in range(1,p):
                vals=partial(p,a); assert max(Counter(vals).values())<=b
                for d in range(1,p):
                    assert sum(vals[i]==vals[i+d] for i in range(p-d))<=d-1
                    nd+=1
    print('partial entries',nc,'difference checks',nd,'largest ratio',maxratio)
    nt=0; nz=0; nfull=0
    for p,K in [(11,5),(19,4),(31,3),(43,3),(59,3),(67,3)]:
        old=None; sizes=[]
        for k in range(1,K+1):
            vals=prefix_values(p,k); zeros={d for d,t in vals.items() if not t}; sizes.append(len(zeros))
            if old is not None:
                for d,t in vals.items():assert t%p**(k-1)==old[d//p]
                assert all(c<=bound(p) for c in Counter(d//p for d in zeros).values())
            assert len(zeros)<=bound(p)**(k-1)
            nt+=len(vals);nz+=len(zeros);old=vals
        print('tree',p,'bound',bound(p),'zero counts',sizes)
        for e in (2,3):
            if p**e>10000:continue
            k=min(e,K); vals=prefix_values(p,k); mod=p**k; z=pow(-2,p**(k-1),mod)
            for s in range(isqrt(2*p**e-1)+1,isqrt(3*p**e-1)+1):
                n=s*s
                if s%2==0 or n%p==0 or pow(-2,n,p)!=1:continue
                c=scaled_coefficients(n,p,e,k)
                assert eval_poly(c,z,mod)==vals[n//p**(e-k+1)]
                nfull+=1
    print('prefix entries',nt,'zero prefixes',nz,'direct square evaluations',nfull)
    p=19; vals=prefix_values(p,3); deep=prefix_values(p,4)
    expected={7:[1,4,6,10,15],13:[0,1,2,3,5,6,8,14,15,17,18]}
    assert [d for d,t in prefix_values(p,2).items() if not t]==[45,51]
    assert [d for d,t in vals.items() if not t]==[980]
    assert not any(t==0 for t in deep.values())
    for r,expected_digits in expected.items():
        actual=[]
        for b in range(p):
            t=vals[(2*p+r)*p+b]; v,u=vunit(t,p,3)
            if v==2 and pow(6*u%p,(p-1)//2,p)==1:actual.append(b)
        assert actual==expected_digits
    print('p19 square third digits',expected)
    x=Symbol('x'); nr=0
    for p,n in [(11,25),(19,45),(43,105)]:
        assert 2*p<=n<3*p and n%4==1 and n%p and pow(-2,n,p)==1
        e=1;k=3;mod=p**k;z=pow(-2,p**(k-1),mod)
        coeff=scaled_coefficients(n,p,e,k);a=eval_poly(coeff,z,mod)
        R=int(resultant(sum(x**j for j in range(n)),sum(c*x**j for j,c in enumerate(coeff)),x))%mod
        va,ua=vunit(a,p,k);vr,ur=vunit(R,p,k)
        assert va==vr and va<k
        assert pow(n*ur*pow(6*ua,-1,p)%p,(p-1)//2,p)==1
        nr+=1;print('full resultant',p,n,va,ua,ur)
    print('full resultant checks',nr)

if __name__=='__main__':main()
