"""Exact reflected dyadic kernel and split quadratic depth support."""
from flint import nmod_poly
from sympy import primerange


def kernel(h):
    coeff = [16//(j&-j)*pow(j//(j&-j), -1, 32)%32 for j in range(1,h+1)]
    return [sum(a*b for a,b in zip(coeff,coeff[k:]))%32 for k in range(h)]


def support(q):
    n=q*q
    assert q%8==1
    odd=(q-1)//((q-1)&-(q-1))
    sizes=[d for d in range(1,2*odd+1) if 2*odd%d==0]
    xs=[]
    checks=0
    for p in map(int,primerange(3,n+1)):
        if p%8 not in (3,5) or pow(p,2*odd,q)!=1:
            continue
        f=next(d for d in sizes if pow(p,d,q)==1)
        P=p
        while P*p<=n:P*=p
        b=n//P
        if b-1<f:continue
        checks+=1
        H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
        X=nmod_poly([0,1],p)
        g=H.gcd(X.pow_mod(n,H)-1)
        if g(1)==0:g//=X-1
        if g.degree():
            xs.append((p,f,g))
    return checks,xs


if __name__=='__main__':
    residues={24:25,25:9,26:1,27:17}
    for h,v in residues.items():
        a=kernel(h)
        assert a[0]==25 and all(x%4==0 for x in a[1:])
        assert [i for i,x in enumerate(a[1:],1) if x%8]==[12,16]
        assert (1-sum(a[1:])+16)%32==v
        print(h,a,v,flush=True)
    # Independent integer Sylvester check, with coefficients reduced mod 32.
    from flint import fmpz_poly
    for n in (25,49,441,841,3249):
        M=1<<(n.bit_length()-1)
        h=16*n//M
        if h not in residues: continue
        a=[M%32]+[0]*(n-1)
        for j in range(1,n+1):
            t=j&-j
            a[j%n]=(a[j%n]+M//t*pow(j//t,-1,32))%32
        got=fmpz_poly([1]*n).resultant(fmpz_poly(a))%32
        assert got==(25 if n==25 else residues[h])
        print('resultant',n,h,got,flush=True)
    checks,xs=support(953)
    print('q953 checks',checks,'support',xs,flush=True)
    assert len(xs)==1 and xs[0][0:2]==(1907,1)
    p=1907
    assert xs[0][2]==nmod_poly([-1461,1],p)*nmod_poly([-1094,1],p)
    s={pow(t,2,953) for t in range(1,953)}
    j=next(j for j in range(1,953) if pow(1461,j,p)==1094)
    assert j not in s
    values=[]
    for x in (1461,1094):
        z=pow(x,p,p*p)
        v,power=p,1
        for i in range(1,953**2+1):
            power=power*z%(p*p)
            c=pow(i//p,-1,p*p) if i%p==0 else p*pow(i,-1,p*p)
            v=(v+power*c)%(p*p)
        assert v%p==0
        values.append(v//p)
    assert values==[551,404]
    print('opposite quadratic labels, depth-one digits',values)
