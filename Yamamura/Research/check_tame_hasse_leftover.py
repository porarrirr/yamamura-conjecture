#!/usr/bin/env python3
"""Compare the tame leftover Hasse formula with independent exact Gram forms."""
from math import lcm
from flint import fmpz_mat, fmpz_poly, fmpz_mod_poly_ctx, nmod_poly


def character(a, p):
    z = pow(int(a) % p, (p-1)//2, p)
    assert z in (1, p-1)
    return 1 if z == 1 else -1


def vp_unit(a, p):
    a = int(a)
    assert a
    v = 0
    while a % p == 0:
        v += 1
        a //= p
    return v, a % p


def polypow_sum(k, X, f):
    if k == 0:
        return X**0, X-X
    a, b = polypow_sum(k//2, X, f)
    s = b*(1+a)%f
    w = a*a%f
    return (w*X%f, (s+w)%f) if k % 2 else (w, s)


def formula(n, p, B, even, even_unit, eta, period=None, trace=False, theta=0):
    """B is the reduced integrally normalized weight, or a short digit.
    For a short digit, even_unit must use the same clearing scale."""
    X = nmod_poly([0,1], p)
    e = n if period is None else 1 + (n-1)%period
    _, GmodB = polypow_sum(e, X, B)
    g = B.gcd(GmodB)
    odd, r = divmod(g, even)
    assert not r and odd.degree()%2 == theta and g(1) and B.degree() >= g.degree()
    j = B//g
    rdeg = n-1-g.degree()
    if j.degree() == 0:
        left = pow(int(j[0]), rdeg%(p-1), p)
    else:
        D = (X-1)*g
        Q = D*j
        if period is not None:
            Q0 = Q
            while Q0[0] == 0:
                Q0 //= X
            assert X.pow_mod(period,Q0)==1 and period%(p-1)==0
        W, rem = divmod(X.pow_mod(e,Q)-1,D)
        assert not rem and W
        left = (pow(int(j.leading_coefficient()), (rdeg-W.degree())%(p-1),p)
                * int(j.resultant(W)) * (-1)**(rdeg*j.degree()%2))%p
    t = even.degree()
    disc = 1 if t == 0 else (-1)**(t*(t-1)//2)*int(even.resultant(even.derivative()))%p
    correction = character((-1)**(t*(t-1)//2+theta*t)*disc*even_unit,p)
    common = eta**(1+theta)*character(left,p)*correction
    out = common*character(g(1),p), common*character(even(1),p)
    if trace:
        print("contacts", (odd.degree(),even.degree()),"leftover", left,
              "even correction", correction, "signs",out)
    return g, left, out


def trace_gram(A,n):
    d=n-1
    c=A.coeffs()
    s=[sum(a*(n*int((i+k)%n==0)-1) for k,a in enumerate(c))
       for i in range(2*d-1)]
    return [[int(s[i+j]) for j in range(d)] for i in range(d)]


def independent_hasse(B,n,p):
    mat=trace_gram(B,n)
    V,U=vp_unit(fmpz_mat(mat).det(),p)
    mod=p**(V+1)
    mat=[[x%mod for x in row] for row in mat]
    d=0
    ds=[]
    while mat:
        m=len(mat)
        k=next((i for i in range(m) if mat[i][i]%p),None)
        if k is None:
            pair=next(((i,j) for i in range(m) for j in range(i) if mat[i][j]%p),None)
            if pair is None:
                mat=[[v//p for v in row] for row in mat]
                mod//=p;d+=1
                continue
            k,j=pair
            for i in range(m):mat[k][i]=(mat[k][i]+mat[j][i])%mod
            for i in range(m):mat[i][k]=(mat[i][k]+mat[i][j])%mod
        mat[k],mat[0]=mat[0],mat[k]
        for row in mat:row[k],row[0]=row[0],row[k]
        a=mat[0][0]
        ds.append((d,character(a,p)))
        inv=pow(a,-1,mod)
        mat=[[(mat[i][j]-mat[i][0]*inv*mat[0][j])%mod for j in range(1,m)]
             for i in range(1,m)]
    k=sum(d%2 for d,c in ds)
    assert sum(d for d,c in ds)==V
    sign=character(-1,p)**(k*(k-1)//2)
    for d,c in ds:sign*=c**(k-d%2)
    return V,character(U,p),sign


def local_eval(B, f, p, n, depth):
    M=fmpz_mod_poly_ctx(p**(depth+1))
    h=M(list(map(int,f.coeffs())))
    x=M([0,1])
    y=x.pow_mod(p**(f.degree()*depth),h)
    assert y.pow_mod(n,h)==1
    return M(list(map(int,B.coeffs()))).compose_mod(y,h)


def synthetic():
    n=25
    X=fmpz_poly([0,1])
    rows=0
    for p, plans in [
        (101,[(1,1),(3,1),(2,3,1),(4,2,3,1),(2,),(2,4),(1,1,2,4,2),(1,),(1,2),(1,3,3),(2,4,1)]),
        (149,[(1,),(2,1),(4,3,2),(1,1),(2,2,2)]),
        (7,[(2,1),(1,1),(4,3)])]:
        gs=nmod_poly([1]*n,p).factor()[1]
        for powers in plans:
            B=fmpz_poly([1])
            data=[]
            for (f,_),d in zip(gs,powers):
                b=fmpz_poly(list(map(int,f.coeffs())))
                t=local_eval(b,f,p,n,1)
                assert all(int(z)%p==0 for z in t.coeffs())
                if t.is_zero(): b+=p
                B*=b**d
                data.append((f,d))
            eta0=independent_hasse(B,n,p)
            eta1=independent_hasse(B*(1-X),n,p)
            v,eta,sign=eta0
            assert eta0[:2]==eta1[:2] and v==sum(f.degree()*d for f,d in data)
            even=nmod_poly([1],p)
            prod_even=1
            for f,d in data:
                if d%2==0:
                    even*=f
                    E=local_eval(B,f,p,n,d)
                    assert not E.is_zero() and all(int(z)%p**d==0 for z in E.coeffs())
                    Eu=nmod_poly([int(z)//p**d for z in E.coeffs()],p)
                    prod_even=prod_even*int(f.resultant(Eu))%p
            g,L,signs=formula(n,p,nmod_poly(list(map(int,B.coeffs())),p),even,prod_even,eta,theta=v%2)
            assert signs==(sign,eta1[2])
            rows+=1
    print(rows,"independent exact Gram comparisons, including mixed odd/even depths")


def actual():
    n,p=25,31
    X=fmpz_poly([0,1])
    L=lcm(*range(1,n+1))
    B=fmpz_poly([L]+[L//i for i in range(1,n+1)])
    t=independent_hasse(B,n,p)
    u=independent_hasse(B*(1-X),n,p)
    assert t[:2]==u[:2]==(2,-1)
    _,_,ans=formula(n,p,nmod_poly(list(map(int,B.coeffs())),p),nmod_poly([1],p),1,t[1])
    assert ans==(t[2],u[2])==(1,-1)
    print("actual",n,p,"verified through independent full trace Gram",ans)

    K=11119682142588319881194177366432206922787803033204093513829016402424939859052335
    for n,p,b,period,unit,roots,signs in [
        (7307**2,102299,521,None,56322,(82597,64415),(-1,1)),
        (K*K,59,8,227985784010710,3,None,(-1,1)),
        (K*K,131,29,16910428693272333051631086641652604545240,101,(58,9),(-1,-1)),
        (K*K,211,14,4635324915321488523170910,34,(188,36),(-1,-1))]:
        X=nmod_poly([0,1],p)
        H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
        g,left,out=formula(n,p,H,nmod_poly([1],p),1,character(unit,p),period)
        expected=nmod_poly([17,20,1],p) if roots is None else (X-roots[0])*(X-roots[1])
        assert g==expected and out==signs
        print("actual",p,"contact",g,"leftover",left,"Hasse",out)


def band4_anchor():
    s=1319661915
    n=s*s; p=331; t=31
    D2=1<<(n.bit_length()-1)
    assert 6*D2<4*n<7*D2
    assert n//p**7==4 and n//p**6==1324 and n//t**12==2
    assert n%p and n%t
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,5)],p)
    g=(X-321)*(X-139)
    assert H.gcd(polypow_sum(n,X,H)[1])==g
    P=p*p
    ds=[]
    for root in (321,139):
        y=pow(root,p,P)
        assert pow(y,n,P)==1
        w=1;a=0;v=0
        coefficients=[pow(j//p,-1,P) if j%p==0 else p*pow(j,-1,P)
                      for j in range(1,1325)]
        for c in coefficients:
            w=w*y%P;a=(a+c*w)%P
        for c in reversed(coefficients):
            v=(v*y+c)%P
        assert a==v*y%P and a%p==0 and a
        ds.append(a//p)
    assert ds==[6,66]
    D=(X-1)*g
    W,r=divmod(X.pow_mod(n,H*D)-1,D)
    assert not r
    rdeg=n-1-g.degree()
    reg=pow(int(H.leading_coefficient()),(rdeg-W.degree())%(p-1),p)*int(H.resultant(W))%p
    assert reg==97
    full=reg*ds[0]*ds[1]%p
    assert full==16 and character(full,p)==1
    G,left,ans=formula(n,p,H,nmod_poly([1],p),1,1)
    assert G==g and left==162 and ans==(1,-1)
    seed=(pow(2,n,t)+1)*pow(3,-1,t)%t
    assert seed==11 and character(seed,t)==-1
    print("sharp Band 4 contact at",p,"square unit",full,"Hasse",ans,"outside",t,seed)

if __name__=="__main__":
    synthetic()
    actual()
    band4_anchor()
