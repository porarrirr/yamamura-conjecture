#!/usr/bin/env python3
"""Exact annihilator cross-label supports, no integer factorization in global controls."""
from collections import Counter
from itertools import combinations,product
from math import gcd,lcm,prod,isqrt,comb
from flint import fmpq_mat,fmpq_poly,fmpz_mat,fmpz_poly,nmod_mat,nmod_poly
from sympy import divisors,primitive_root

X=fmpz_poly([0,1]); ONE=fmpz_poly([1])


def valuation(x,p):
    assert x
    v=0
    while x%p==0:
        x//=p
        v+=1
    return v


def remove_support(v,s):
    while (g:=gcd(v,s))!=1:v//=g
    return v


def rowbasis(rows,m):
    H=fmpz_mat(rows).hnf()
    return fmpz_mat([[int(H[i,j]) for j in range(m)] for i in range(m)])


def congruence_lattice(D,rows,m):
    """Row basis of x with rows*x ≡ 0 mod D, via dual HNF."""
    aux=[[D*int(i==j) for j in range(m)] for i in range(m)]
    rows=list(rows)
    # Incremental dual HNF keeps the work in dimension m, and discards a
    # constraint once its exact remainder in the current row lattice is 0.
    basis=aux
    for row in rows:
        remainder=[v%D for v in row]
        for j in range(m):
            scale=remainder[j]//basis[j][j]
            if scale:
                for k in range(j,m):remainder[k]-=scale*basis[j][k]
        if any(remainder):
            basis=rowbasis(basis+[remainder],m).tolist()
        if all(basis[j][j]==1 for j in range(m)):break
    B=fmpz_mat(basis)
    assert B.det()>0
    if D.bit_length()<20000:
        assert B==rowbasis(rows+aux,m)
    solution=fmpq_mat(B).inv()*D
    assert all(solution[i,j].denominator==1 for i in range(m) for j in range(m))
    L=[[int(solution[j,i]) for j in range(m)] for i in range(m)]
    assert all(sum(row[j]*v[j] for j in range(m))%D==0 for row in rows for v in L)
    assert abs(int(fmpz_mat(L).det())*int(B.det()))==D**m
    return L


def sum_norm(L,R):
    return abs(int(rowbasis(L+R,len(L)).det()))


def trace_basis(h):
    vals=[fmpz_poly([2]),X]
    for _ in range(1,h):
        vals.append(X*vals[-1]-vals[-2])
    return vals[:h+1]


def trace_polys(n):
    """Monic minimal real polynomials for every conductor d>1."""
    pols={1:X-1}
    for d in divisors(n)[1:]:
        p=X**d-1
        for k,r in pols.items():
            if d%k==0:
                p,b=divmod(p,r); assert not b
        pols[d]=p
        h=p.degree()//2
        C=trace_basis(h)
        yield d, fmpz_poly([p[h]])+sum((p[h+k]*C[k] for k in range(1,h+1)),fmpz_poly())


def harmonic_jets(n):
    L=lcm(*range(1,n+1))
    a=[L]+[L//j for j in range(1,n+1)]+[0]
    h=(n+1)//2
    P=2*fmpz_poly([a[h]]); D=fmpz_poly()
    vals=trace_basis(h)
    u0,u1=fmpz_poly(),ONE
    for j in range(1,h+1):
        P+=(a[h-j]+a[h+j])*vals[j]
        D+=(a[h-j]-a[h+j])*u1
        u0,u1=u1,X*u1-u0
    return P**2,(X*X-4)*D**2


def ratio_mod(U,H,Q):
    q=fmpq_poly(Q)
    h=fmpq_poly(H)%q
    u=fmpq_poly(U)%q
    g,v,_=h.xgcd(q)
    assert g==1
    r=u*v%q
    assert r*h%q==u
    return r


def convert_rows(r):
    D=lcm(*(x.denominator for row in r for x in row))
    return int(D),[[int(x*D) for x in row] for row in r]


def global_test(n,e,gen):
    U,V=harmonic_jets(n)
    Q=dict(trace_polys(n)); m=Q[e].degree()
    parts=[];D=1
    for d,q in Q.items():
        if d%e:continue
        rho=ratio_mod(U,U-V,q)
        D=lcm(D,int(rho.denom()))
        root=fmpq_poly(trace_basis(d//e)[-1]%q)
        assert fmpq_poly(Q[e])(root)%fmpq_poly(q)==0
        columns=[];v=rho
        for _ in range(m):
            columns.append((v.numer(),int(v.denom())))
            v=v*root%q
        parts.append((q.degree(),columns))
    A=[]
    for N,columns in parts:
        cc=[]
        for f,d in columns:
            assert D%d==0
            cc.append([int(f[j])*(D//d) for j in range(N)])
        A+=list(zip(*cc))
    lattice=congruence_lattice(D,A,m)
    largest=lcm(*(D//gcd(D,row[0]) for row in A))
    assert D%largest==0
    # Independent absolute intersection: least rational scalar in b.
    M=fmpq_mat(fmpz_mat(lattice)).transpose()
    sol=M.solve(fmpq_mat([[1]]+[[0]]*(m-1)))
    assert lcm(*(sol[i,0].denominator for i in range(m)))==largest
    div=m
    root=trace_basis(gen)[-1]%Q[e]
    def rotate(v):
        s=fmpz_poly()
        for x in reversed(v):s=(s*root+x)%Q[e]
        return [int(s[i]) for i in range(m)]
    R=lattice
    cap=[]
    for k in range(1,div):
        R=[rotate(v) for v in R]
        cap.append(sum_norm(lattice,R))
    assert sorted(map(rotate,R))==sorted(lattice)
    assert cap==list(reversed(cap))
    absnorm=abs(int(fmpz_mat(lattice).det()))
    assert all(absnorm%x==0 for x in cap)
    eligible=remove_support(lcm(*cap),2*n)
    allcaps=prod(remove_support(v,2*n) for v in cap)
    J=isqrt(allcaps)
    assert J*J==allcaps
    print("actual global",n,"E conductor",e,"dimension",m,
          "annihilator norm bits",absnorm.bit_length(),"cross label good lcm",eligible,
          "square-root cap",J,flush=True)
    return J


def rationally_silent_unit(e,p,roots,expected,extra=None):
    # Complete splitting in the chosen real subfield is explicit.
    n=e*e
    Q=dict(trace_polys(n));U,V=harmonic_jets(n)
    z=nmod_poly([0,1],p)
    mod=lambda P:nmod_poly([int(c)%p for c in P.coeffs()],p)
    assert prod((z-r for r in roots),start=z-z+1)==mod(Q[e])
    values=[]
    for r in roots:
        f=1
        for d in (e,n):
            q=mod(Q[d]);label=mod(trace_basis(d//e)[-1])
            factor=(label-r).gcd(q)
            assert factor.degree()==(1 if d==e else e)
            H=mod(U-V)%factor
            f=f*int(factor.resultant(H))%p
        values.append(f)
    assert values==expected
    signs=[pow(v,(p-1)//2,p) for v in values]
    assert signs.count(p-1)==2 and prod(signs)%p==1
    if extra is not None:
        assert pow(extra,(p-1)//2,p)==1
    # The relative H=4 A*Abar product differs by a square scalar.
    print("rationally silent E-local nonsquare",n,p,roots,values,flush=True)


def q5_residue_square_certificate():
    # An exact Hilbert probe independent of the narrow-class argument:
    # δ=17−12θ, with θ²+θ−1=0, is supported over the silent 349.
    n,e,p=25,5,349
    Q=dict(trace_polys(n))
    delta=17-12*X
    conjugate=29+12*X
    assert delta*conjugate%Q[e]==349 and Q[e].resultant(delta)==349
    roots=[205,143]
    assert [int(delta(r))%p for r in roots].count(0)==1
    # The only good crossed label ideal is (31); here δ/δ^σ=(δ/15)^2.
    mod=nmod_poly([int(x)%31 for x in Q[e].coeffs()],31)
    gamma=nmod_poly([17,-12],31)
    sig=nmod_poly([29,12],31)
    w=gamma*pow(15,-1,31)
    assert (gamma-w*w*sig)%mod==0
    rationally_silent_unit(e,p,roots,[253,187],31)


def split_harmonic_row(n,p,expected):
    e=0
    while p**(e+1)<=n:e+=1
    pp=p**e
    z=nmod_poly([0,1],p)
    A=nmod_poly([0]+[pow(j,-1,p) for j in range(1,n//pp+1)],p)
    if not e:A+=1
    G=(pow(z,n,A)-1).gcd(A)
    if G(1)==0:G//=z-1
    assert G==prod((z-root for root,_ in expected),start=z-z+1)
    values=[]
    for r,d in expected:
        assert pow(r,d,p)==1 and (d==1 or r!=1)
        mod=p*p
        lift=(r+p*(-((pow(r,d,mod)-1)//p)*pow(d*pow(r,d-1,p),-1,p)%p))%mod
        assert lift%p==r and pow(lift,d,mod)==1
        s=pp%mod;w=1
        for j in range(1,n+1):
            h=j;digit=e
            while h%p==0:h//=p;digit-=1
            w=w*lift%mod
            s=(s+p**digit*pow(h,-1,mod)*w)%mod
        assert s%p==0 and s
        values.append(1)
    assert all(a*b%p!=1 for (a,_),(b,_) in combinations(expected,2))
    return values


def period_rows(q,m,p,z):
    g=int(primitive_root(q))
    return [sum(pow(z,pow(g,k,q),p) for k in range(j,q-1,m))%p for j in range(m)]


def recorded_pair(n,p,q,m,roots,expect_same):
    depths=split_harmonic_row(n,p,roots)
    labels=[period_rows(q,m,p,pow(z,d//q,p)) for z,d in roots]
    assert all(d%q==0 for _,d in roots)
    assert (labels[0]==labels[1])==expect_same
    # The E-period basis separates all labels at the unramified split p.
    base=labels[0]
    orbit=[base[i:]+base[:i] for i in range(m)]
    assert int(nmod_mat(orbit,p).det())!=0
    D=p**max(depths)
    rows=[[p**(max(depths)-k)*v for v in row] for row,k in zip(labels,depths)]
    I=congruence_lattice(D,rows,m)
    b=[]
    rot=lambda v:v[-1:]+v[:-1]
    R=I
    for s in range(1,m):
        R=[rot(v) for v in R]
        b.append(valuation(sum_norm(I,R),p))
    expected=sum(b)
    assert expected== (0 if expect_same else 2)
    assert expected%2==0
    assert all(v==1 for v in depths)
    print("actual local pair",n,p,"same E label",expect_same,
          "twisted annihilator budget",b,"geometric pair-min",1,flush=True)


def synthetic():
    # Exact support and cap≤Fitting cap≤tensor, including depth imbalance.
    count=0
    for a,b in product(((0,),(1,),(3,),(1,5),(2,3,10),()),repeat=2):
        sa,sb=sum(a),sum(b)
        A,B=max(a,default=0),max(b,default=0)
        tensor=sum(min(x,y) for x in a for y in b)
        assert min(A,B)<=min(sa,sb)<=tensor
        assert bool(min(A,B))==bool(tensor)
        count+=1
    for r,f in ((3,1),(2,2),(2,3),(1,5),(3,2)):
        t=list(range(1,r+1))
        ordered=0
        for shift in range(1,r*f):
            ordered+=f*sum(min(t[i],t[(i+shift)%r]) for i in range(r))
        assert ordered==2*(f*f*sum(min(a,b) for a,b in combinations(t,2))+comb(f,2)*sum(t))
    print("synthetic depth profiles",count,flush=True)


def composite_441():
    """Both the retained cap and the cross-conductor cap, then a local witness."""
    n,e,p=441,7,461
    assert global_test(n,e,3)==1
    polys=dict(trace_polys(n))
    U,V=harmonic_jets(n); H=U-V
    D={d:int(ratio_mod(U,H,q).denom()) for d,q in polys.items()}
    retained=lcm(*(D[d] for d in D if d%e==0))
    omitted=lcm(*(D[d] for d in D if d%e))
    assert (retained.bit_length(),omitted.bit_length())==(274316,5081)
    assert gcd(remove_support(retained,2*n),remove_support(omitted,2*n))==1
    def mod(poly):
        return nmod_poly([int(c)%p for c in poly.coeffs()],p)
    h=mod(H)
    roots=sorted(int(r) for r,_ in mod(polys[e]).roots())
    assert roots==[221,266,434]
    omitted_res=prod(int(mod(q).resultant(h)) for d,q in polys.items() if d%e)%p
    vals=[omitted_res]*3
    for d,q in polys.items():
        if d%e:continue
        q=mod(q); E=mod(trace_basis(d//e)[-1])%q
        factors=[q.gcd(E-r) for r in roots]
        assert prod(factors,start=nmod_poly([1],p))==q
        for j,factor in enumerate(factors):
            vals[j]=vals[j]*int(factor.resultant(h))%p
    assert vals==[391,453,277]
    assert [pow(v,(p-1)//2,p) for v in vals]==[1,460,460]
    print("actual full composite",n,"cross-cut gcd 1",p,roots,vals,flush=True)


if __name__=="__main__":
    from sys import argv
    if argv[1:]==["--composite-441"]:
        composite_441()
        raise SystemExit(0)
    assert not argv[1:]
    synthetic()
    for case in ((25,5,2),(49,7,2),(81,9,2)):
        c=global_test(*case)
        if case==(49,7,2):
            assert c==1
            rationally_silent_unit(7,71,[52,14,4],[43,67,21])
        if case==(25,5,2):
            assert c==31 and 31%5==1
            rationally_silent_unit(5,79,[49,29],[7,48],31)
            q5_residue_square_certificate()
    recorded_pair(908209,1907,953,7,((1461,953),(1094,953)),True)
    # Independently compute the exact above-degree critical gcd, not just
    # the two preselected evaluations from PR #467.
    p,n=213859,106929
    z=nmod_poly([0,1],p)
    A=nmod_poly([1]+[pow(i,-1,p) for i in range(1,n+1)],p)
    G=(pow(z,n,A)-1).gcd(A)
    assert G.degree()==2
    gg=G.factor()[1]
    assert all(g.degree()==1 and e==1 for g,e in gg)
    rs=tuple((-int(g[0])%p,35643) for g,e in gg)
    assert all(pow(r,35643,p)==1 and pow(r,11881,p)!=1 and pow(r,327,p)!=1 for r,_ in rs)
    recorded_pair(n,p,109,3,rs,False)
