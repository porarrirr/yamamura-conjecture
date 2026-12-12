"""Exact degree 5^46298 orientation residual, Python/FLINT."""
from itertools import product
from math import prod
from flint import nmod_poly
from sympy import primerange, primitive_root


def bit(a, p):
    v = pow(a % p, (p-1)//2, p)
    assert v in (1,p-1)
    return int(v == p-1)


def band(n,p):
    lo,hi=0,1
    while p**hi<=n:
        hi*=2
    while hi-lo>1:
        j=(lo+hi)//2
        if p**j<=n:
            lo=j
        else:
            hi=j
    z=p**lo
    return lo,n//z,(n*p//z)%p


def contact_data(n,p):
    e,b,c=band(n,p)
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
    m=1
    while (p-1)%(m*5)==0:
        m*=5
    extra=1
    while 5*extra<=b:
        extra*=5
    assert m*extra<=n
    C=H.gcd(X.pow_mod(m*extra,H)-1)
    return e,b,c,H,C,m*extra


def divided_digits(p,b,c,contacts):
    M=p*p
    inv=[0]+[pow(j,-1,p) for j in range(1,p)]
    ds={}
    for r in contacts:
        y=pow(r,p,M)
        assert pow(y,p-1,M)==1
        shell1=sum(pow(y,i,M)*pow(i,-1,M) for i in range(1,b+1))
        s=0
        z=1
        for i in range(1,b*p+c+1):
            z=z*r%p
            s+=z*inv[i%p]
        v=(shell1+p*s)%M
        assert v and v%p==0
        ds[r]=v//p
    return ds


def branch(row, p, n, exponent):
    # All contacts in this finite census are rational simple stationary
    # roots of G; repeated factors of H are also allowed in the product.
    e,b,c,H,C,_=row
    roots=[r for r in range(1,p) if C(r)==0]
    assert roots and len(roots)==C.degree() and 1 not in roots
    X=nmod_poly([0,1],p)
    z=pow(int(primitive_root(p)),(p-1)//5,p)
    zlabels={pow(z,j,p):j for j in range(1,5)}
    digits=divided_digits(p,b,c,roots)
    par={}
    level={}
    for r in roots:
        v=r
        j=1
        while pow(v,5,p)!=1:
            v=pow(v,5,p)
            j+=1
        assert v in zlabels
        par[r]=int(zlabels[v] in (2,3))
        level[r]=j
    lc,fac=H.factor()
    counts=[]
    mods=[]
    for k in (0,1):
        T=[r for r in roots if par[r]==k]
        labels=[pow(z,j,p) for j in range(1,5) if int(j in (2,3))==k]
        size=(n-1)//2-len(T)
        reg=pow(int(lc),size%(p-1),p)
        for f,mul in fac:
            contact=next((r for r in roots if f==X-r),None)
            if contact is not None:
                r=contact
                Y=r
                value=1
                for j in range(exponent):
                    for v in labels:
                        w=(Y-v)%p
                        if w:
                            value=value*w%p
                        else:
                            assert r in T and j==level[r]-1
                            value=value*pow(5,j,p)*Y*pow(r,-1,p)%p
                    Y=pow(Y,5,p)
                for s in T:
                    if s!=r:
                        value=value*pow(r-s,-1,p)%p
            else:
                Y=X%f
                P=X**0
                for _ in range(exponent):
                    for v in labels:
                        P=(P*(Y-v))%f
                    Y=Y.pow_mod(5,f)
                value=int(f.resultant(P))
                for r in T:
                    value=value*pow(int(f(r)),-1,p)%p
            if f.degree()*size%2:
                value=-value
            assert value%p
            reg=reg*pow(value,mul,p)%p
        counts.append(len(T))
        mods.append(reg*prod(digits[r] for r in T)%p)
    return z,roots,par,level,digits,counts,mods


def full_1051(n,row):
    p=1051
    e,b,c,H,g,m=row
    X=nmod_poly([0,1],p)
    assert (e,b,c,m)==(10709,371,360,3125)
    roots=(671,254)
    assert g==(X-roots[0])*(X-roots[1])
    assert pow(671,5,p)==1 and pow(254,5,p)==710
    assert pow(671,3,p)==710
    B=H//g
    assert B.gcd(g).degree()==0
    # Compute the total regular norm independently of the branch routine:
    # use X^n-1 over each irreducible factor and divide by X-1.
    lc, factors=B.factor()
    reg=pow(int(lc),(n-1)%(p-1),p)
    for f,k in factors:
        if f==X-1:
            term=n%p
        else:
            E=n%(p**f.degree()-1)
            term=int(f.resultant(X.pow_mod(E,f)-1))*pow(int(f.resultant(X-1)),-1,p)%p
        assert term
        reg=reg*pow(term,k,p)%p
    for r in roots:
        reg=reg*(n%p)*pow(r,-1,p)*pow(r-1,-1,p)*pow(int(B(r)),-1,p)%p
    reg=reg*pow(-(roots[0]-roots[1])**2,-1,p)%p
    ds=divided_digits(p,b,c,roots)
    assert ds=={671:718,254:953}
    assert reg==61 and reg*prod(ds.values())%p==80 and bit(80,p)==0
    labs=[671,710]
    assert sum(bit(1-pow(lab,t,p),p) for lab in labs for t in (4,3))%2==1
    print("mixed square-local 1051: norms",reg,ds,"full unit",80,"twist",3,flush=True)


def jet_table():
    for de,e0,e1,f0,f1,u0,u1,v0,v1 in product(range(2),repeat=9):
        delta=e0^f0
        a=u0^v0
        w=e1^f1
        mixed=de*(e0*f1+e1*f0)+e0*v1+e1*v0+u0*f1+u1*f0
        sl=de*(e0+1)*e1+e0*u1+e1*u0
        sr=de*(f0+1)*f1+f0*v1+f1*v0
        assert (mixed+sl+sr)%2==((de*(1+delta)+a)*w+delta*(u1+v1))%2


def run():
    jet_table()
    exponent=46298
    n=5**exponent
    M=1<<(n.bit_length()-1)
    assert 6*M<=4*n<7*M
    good=[]
    nontrivial=[]
    for p in primerange(3,10001):
        if p%5!=1:
            continue
        good.append(p)
        row=contact_data(n,p)
        if row[4].degree()==0:
            continue
        if p==1051:
            full_1051(n,row)
            nontrivial.append((p,1,1,0))
            continue
        z,roots,par,level,digits,depth,units=branch(row,p,n,exponent)
        # Independently computed from the quadratic-label branch resultants.
        d=sum(depth)%2
        U=bit(prod(units),p)
        b1=depth[1]%2
        v1=bit(units[1],p)
        delta=int(p%4==3)
        K=bit(1-pow(z,4,p),p)^bit(1-pow(z,3,p),p)
        mix=((delta*(1+d)+U)*b1+d*v1)%2
        absolute=(delta*b1+d*K)%2
        # Independently evaluate the two absolute-character entries
        # contributing to the coefficient of (T+1)^2 in a four-letter word.
        direct_abs=0
        for r in roots:
            lab=pow(r,5**(level[r]-1),p)
            direct_abs ^= bit(1-pow(lab,4,p),p)^bit(1-pow(lab,3,p),p)
        assert direct_abs==absolute
        nontrivial.append((p,mix,absolute,mix^absolute))
        print("split",p,"roots",roots,"depths",depth,"units",units,
              "K",K,"mixed/absolute/diff",mix,absolute,mix^absolute,flush=True)
    expected=[(11,1,1,0),(101,0,0,0),(241,0,1,1),(251,1,1,0),(401,0,0,0),(1051,1,1,0)]
    assert nontrivial==expected and len(good)==306
    assert [sum(row[j] for row in nontrivial)%2 for j in (1,2,3)]==[1,0,1]
    print("split-prime census",len(good),"through 10000; rational nonsquare required above 10000")


if __name__=="__main__":
    run()
