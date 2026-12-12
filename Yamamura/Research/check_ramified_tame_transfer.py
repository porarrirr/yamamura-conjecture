#!/usr/bin/env python3
"""Exact determinant squareclasses and Hasse signs in the descended tame algebra."""
from flint import fmpz_mod_poly_ctx, nmod_poly

def diagonal(h, a, p, initial_k):
    """Diagonal (depth, unit mod p) via orthogonal congruence, not similarity."""
    mod=p**initial_k
    B=[[h[(-i-j)%a] for j in range(a-1)] for i in range(a-1)]
    data=[]
    depth=0
    while B:
        d=len(B)
        i=next((i for i in range(d) if B[i][i]%p),None)
        if i is None:
            off=next(((i,j) for i in range(d) for j in range(i) if B[i][j]%p),None)
            if off is None:
                if depth+1>=initial_k:
                    return None
                depth+=1
                mod//=p
                B=[[t//p for t in row] for row in B]
                continue
            i,j=off
            for k in range(d):
                B[i][k]=(B[i][k]+B[j][k])%mod
            for k in range(d):
                B[k][i]=(B[k][i]+B[k][j])%mod
        B[0],B[i]=B[i],B[0]
        for r in B:
            r[0],r[i]=r[i],r[0]
        u=B[0][0]
        data.append((depth,u%p))
        inv=pow(u,-1,mod)
        for i in range(1,d):
            c=B[i][0]*inv%mod
            for j in range(i,d):
                B[i][j]=B[j][i]=(B[i][j]-c*B[0][j])%mod
        B=[row[1:] for row in B[1:]]
    return data


def vp(n,p):
    assert n
    v=0
    while n%p==0:
        v+=1
        n//=p
    return v

def extract(n,p):
    s=vp(n,p)
    assert s>0
    m=n//p**s
    h=0
    b=n
    while b>=p:
        b//=p
        h+=1
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    return m,h,h-s+1,(X.pow_mod(m,H)-1).gcd(H)

def folded(n,p,h,m,k,truncate_periods=True):
    mod=p**k
    out=[0]*m
    out[0]=p**h % mod  # the fixed constant
    for v in range(max(0,h-k+1),h+1):
        d=p**v
        stop=n//d
        if truncate_periods:
            stop%=m*p**(k-h+v)
        for j in range(1,stop+1):
            if j%p:
                out[d*j%m]=(out[d*j%m] + p**(h-v)*pow(j,-1,mod)) % mod
    return out

def depths(n,p):
    m,h,gap,exception=extract(n,p)
    k=gap+1
    P=p**k
    ctx=fmpz_mod_poly_ctx(P)
    X=ctx([0,1])
    coeffs=folded(n,p,h,m,k)
    rows=[]
    for g,_ in exception.factor()[1]:
        f=g.degree()
        lift=ctx([int(c) for c in g.coeffs()])
        y=X.pow_mod(p**(f*(k-1)),lift)
        assert y.pow_mod(m,lift)==ctx([1])
        B=ctx(coeffs).compose_mod(y,lift)
        ds=[vp(int(c),p) for c in B.coeffs() if c]
        if not ds:
            return None
        d=min(ds)
        assert 0<d<=gap
        rows.append((tuple(int(c) for c in g.coeffs()),d))
    return rows

def statistics(diag,p):
    sign=0
    val=sum(v for v,_ in diag)
    odd=sum(v%2 for v,_ in diag)
    unit=1
    for v,u in diag:
        unit=unit*u%p
        sign+=int(pow(u,(p-1)//2,p)==p-1)*(odd-v%2)
    sign+=odd*(odd-1)//2*((p-1)//2)
    return val,unit,(-1)**(sign%2)

def tame(n,p):
    m,h,gap,_=extract(n,p)
    ds=depths(n,p)
    if ds is None:
        return None
    k=gap+1
    mod=p**k
    c=folded(n,p,h,m,k)
    results=[]
    for w in ((1,-2,1),(1,-1)):
        coeffs=[sum(wj*c[(i-j)%m] for j,wj in enumerate(w))%mod for i in range(m)]
        d=diagonal(coeffs,m,p,k)
        assert d is not None
        results.append(statistics(d,p))
    return m,ds,results

if __name__=="__main__":
    data=((111**2,37,9,(11,1),1),(465**2,31,225,(24,1),1),
          (117**2,3,169,(2,1),0))
    for n,p,m,g,v in data:
        tt,ds,rows=tame(n,p)
        assert tt==m and ds==[(g,1)]
        assert all(row[0]==v for row in rows)
        if v==0:
            assert rows==[(0,1,1),(0,1,1)]
        else:
            # All depths except the isolated stationary, nonidentity linear
            # orbit are zero; its wild multiplicity in the full norm is a.
            assert (-g[0])%p!=1
            assert n//m%2==1
        t,h,gap,_=extract(n,p)
        assert folded(n,p,h,t,gap+1)==folded(n,p,h,t,gap+1,False)
        print(n,p,"tame dimension",m-1,"depth",ds,"tame determinant/sign",rows,
              "full cleared resultant valuation", (n//m if v else n//m-1),flush=True)
    for n,p,m,k in ((225,3,25,2),(729,3,1,3),(1521,3,169,2),
                    (2475,5,99,2),(9801,11,81,2)):
        h=0
        t=n
        while t>=p:
            t//=p
            h+=1
        assert folded(n,p,h,m,k)==folded(n,p,h,m,k,False)
    print("eight periodic/direct folded-input comparisons")
