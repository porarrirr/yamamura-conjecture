#!/usr/bin/env python3
"""Exact rank-stratified Hasse computations from a single cyclic Newton lift."""
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from flint import fmpz, fmpz_mat, fmpz_mod_poly_ctx, fmpz_poly

def cyclic_product(ctx,a,b,n):
    c=[fmpz(int(x)) for x in (ctx(a)*ctx(b)).coeffs()]
    c+=[0]*(n-len(c))
    return [c[i]+c[i+n] if i+n<len(c) else c[i] for i in range(n)]

def weighted_jets(n,r):
    """Return W and jets for z^e, 0<=e<=2r+1 (one lift)."""
    L=lcm(*range(1,n+1));a=[L+L//n]+[L//j for j in range(1,n)]
    G=fmpz_poly([1]*n);W=G.resultant(fmpz_poly(a)%G)
    top=1<<(n.bit_length()-1)
    assert W>0 and W%2
    bound=(n-1)*(L*(1+n.bit_length()))**(n-2)
    bits=(2*bound).bit_length()
    inv=[int(i==n-top) for i in range(n)]
    k=1
    while k<bits:
        j=min(2*k,bits);M=fmpz(1)<<j
        ctx=fmpz_mod_poly_ctx(M)
        err=[-x for x in cyclic_product(ctx,a,inv,n)];err[0]+=1
        if j==bits:
            beta=(sum(inv)*(1+sum(err)))%M
            js=[]
            for e in range(2*r+2):
                ix=(-e)%n
                alpha=inv[ix]+sum(inv[(ix-i)%n]*err[i] for i in range(n))
                t=(W*(n*alpha-beta))%M
                if 2*t>M:t-=M
                assert abs(t)<=bound
                js.append(t)
            return W,js
        delta=cyclic_product(ctx,inv,err,n)
        inv=[(a+b)%M for a,b in zip(inv,delta)]
        k=j
    raise AssertionError("invalid lift length")

def direct(n,weights):
    """Independent integer cofactor check via a full multiplication pencil."""
    L=lcm(*range(1,n+1));G=fmpz_poly([1]*n)
    A=fmpz_poly([L]+[L//i for i in range(1,n+1)])%G
    X=fmpz_poly([0,1]);cur=-A;cols=[]
    for _ in range(n-1):
        a=cur.coeffs();cols.append(a+[0]*(n-1-len(a)));cur=cur*X%G
    mat=fmpz_mat(list(map(list,zip(*cols))))
    d=mat.det();iv=mat.inv()
    for e in range(len(weights)):
        # Tr(M_z^e M_A^-1) using sparse x action over the power basis.
        une=[fmpz_poly([int(iv[i,j]*d) for i in range(n-1)]) for j in range(n-1)]
        s=sum((u*X**e%G)[j] for j,u in enumerate(une))
        assert -s==weights[e]
    return d

def inverse_minors(n,W,w,k,r):
    m=n-1;D=(n if k==2 else 1)*W
    a=[w[i] if k==2 else w[i]-w[i+1] for i in range(2,2*r+1)]
    ds={m:D}
    for j in range(1,r+1):
        H=fmpz_mat([[a[u+v] for v in range(j)] for u in range(j)])
        q,rem=divmod(D*H.det(),(n*W)**j)
        assert rem==0
        ds[m-j]=q
    return ds

def supported(a,C):
    if not a:return C
    t=abs(a)
    while (g:=gcd(t,C))>1:t//=g
    return abs(a)//t

def rank_strata(n,C,ds,r):
    """Full-primary strata; a remainder means ranks exceeding the jet cap."""
    m=n-1; rem=C; ans=[]
    for t in range(2,r+1):
        cut=m-t
        bad=supported(rem,abs(int(ds[cut])))
        good=rem//bad
        if good>1:ans.append((t,good))
        rem=bad
        if rem==1:break
    return ans,rem

def suffix_diag(n,ds,r):
    m=n-1;i=m-r;ans=[]
    assert ds[i] and ds[m]
    while i<m:
        if ds[i+1]:
            ans.append(int(ds[i]*ds[i+1]));i+=1
        else:
            t=-int(ds[i]*ds[i+2])
            assert t>0 and isqrt(t)**2==t
            ans.extend((1,-1));i+=2
    return ans

def J(v,u):
    if u==1:return 1
    z=int(fmpz(v).jacobi(u));assert abs(z)==1
    return z

def even_restricted(d,C):
    u=[supported(a,C) for a in d];v=[a//b for a,b in zip(d,u)]
    z=prod(u);assert isqrt(z)**2==z
    r=sum(t%4==3 for t in u);assert r%2==0
    return (-1)**(r//2)*prod(J(a,b) for a,b in zip(v,u))

def binary_depth_modulus(n,w,k,S):
    c=w[2:5]
    if k==1:
        c=[]
        for i in range(2,5):
            q,r=divmod(w[i]-w[i+1],n)
            assert r==0
            c.append(q)
    depth=gcd(*map(int,c))
    assert depth
    return supported(depth,S)

def unit(z,p):
    v=0
    while z%p==0:z//=p;v+=1
    return v,int(z%p)

def local(d,p):
    dat=[unit(a,p) for a in d]
    ans=1
    for (r,u),(s,v) in combinations(dat,2):
        val=(-1 if r*s%2 else 1)*pow(u,s%2,p)*pow(v,r%2,p)
        if pow(val,(p-1)//2,p)==p-1:ans=-ans
    return ans

def full_gram_minor(n,k,size):
    L=lcm(*range(1,n+1));X=fmpz_poly([0,1])
    A=fmpz_poly([L]+[L//i for i in range(1,n+1)])
    B=(1-X)**k*A%(X**n-1)
    return fmpz_mat([[B[-(i+j)%n] for j in range(size)] for i in range(size)]).det()

def synthetic():
    # Descending rank partition with degree 2 and degree 3 at unequal primes.
    # Diagonal coefficients 3,5,15,1 permuted so all unit lines precede
    # the contacts at each prime. The leading minor property is explicit.
    a,b=3,5
    mat=[1,a,(a*b)**2,a*b*b]  # both coranks are two except 3, where three vanish
    d={i:prod(mat[:i]) for i in range(5)}
    st,left=rank_strata(5,3**7*5**2,d,4)
    assert st==[(2,5**2),(3,3**7)] and left==1
    for r,C in st:
        p=3 if C%3==0 else 5
        diag=suffix_diag(5,d,r)
        if unit(prod(mat),p)[0]%2==0:
            assert local(diag,p)==local(mat,p)
    # Corank two at a non-squarefree composite support; unequal
    # depths (1,3) at 3 and (2,4) at 5, with square determinant.
    a=3*5**2;t=3*5;d0=7
    diag=[1,d0,a,d0*a*t*t]
    d={i:prod(diag[:i]) for i in range(5)}
    S=3**7*5**4
    st,left=rank_strata(5,S,d,3)
    assert st==[(2,S)] and left==1
    assert local(diag,3)*local(diag,5)==even_restricted(suffix_diag(5,d,2),S)==-1
    assert J(-d[2],supported(d[3],S))==-1
    # Zero last proper minor: a hyperbolic tail, after a unit block.
    d={1:2,2:0,3:-18}
    assert suffix_diag(4,d,2)==[1,-1]
    assert even_restricted([1,-1],3)==1

def main(n,r,expectedC):
    W,w=weighted_jets(n,r)
    C=gcd(int(W),int(w[0]))
    assert C==expectedC
    if n<=49:assert direct(n,w)==W
    signs=[]
    for k in (2,1):
        ds=inverse_minors(n,W,w,k,r)
        if n<=81:
            for i,d in ds.items():assert full_gram_minor(n,k,i)==d
        st,left=rank_strata(n,C,ds,r);assert left==1
        total=1
        for rank,S in st:
            d=suffix_diag(n,ds,rank);s=even_restricted(d,S);total*=s
            p=31 if n==25 else 3
            assert supported(S,p)==S and local(d,p)==s
            val,u=unit(W,p)
            if rank==2:
                same_modulus=binary_depth_modulus(n,w,k,S)
                other=binary_depth_modulus(n,w,3-k,S)
                assert n%p==0 or same_modulus==other
                if not val%2 and pow(u,(p-1)//2,p)==1:
                    assert J(-ds[n-3],same_modulus)==s
                    assert not ds[n-2] or J(-ds[n-3],supported(ds[n-2],S))==s
        signs.append(total)
        print(n,k,"content",C,"strata",st,"sign",total,flush=True)
    assert signs==([1,-1] if n==25 else [1,1])

def two_contact_anchor(n,p):
    """Independent local lift on a tame rank-two factor, no large jets."""
    C=fmpz_mod_poly_ctx(p);B=fmpz_mod_poly_ctx(p*p)
    x=C([0,1]);G=C([1]*n);L=lcm(*range(1,n+1))
    coeff=[L]+[L//j for j in range(1,n+1)];A=C(coeff)
    g=G.gcd(A);assert g.degree()==2
    q=G//g
    g0=B([int(v) for v in g.coeffs()])
    q0=B([int(v) for v in q.coeffs()])
    e=[int(v) for v in (B([1]*n)-g0*q0).coeffs()]
    assert all(v%p==0 for v in e)
    a=C([v//p for v in e])*(q%g).inverse_mod(g)%g
    gl=g0+B([p*int(v) for v in a.coeffs()])
    v=[int(z) for z in (B(coeff)%gl).coeffs()]
    assert all(z%p==0 for z in v)
    u=C([z//p for z in v]);ui=u.inverse_mod(g)
    norm=int(q.resultant(A))*int(g.resultant(u))%p
    assert norm and pow(norm,(p-1)//2,p)==1
    jet=[]
    for j in range(2,6):
        t=x.pow_mod(j,g)*ui%g
        jet.append(norm*(2*int(t[0])-int(t[1])*int(g[1]))%p)
    pair=[]
    for k in (2,1):
        if k==2:
            a,b,c=jet[:3]
            leading=(a*c-b*b)*pow(n*norm,-1,p)%p
        else:
            a,b,c=((u-v)%p for u,v in zip(jet,jet[1:]))
            leading=(a*c-b*b)*pow(n*n*norm,-1,p)%p
        assert leading
        char=pow(-leading,(p-1)//2,p)
        # If the unit leading minor has nonresidue negative, the
        # normalized binary tail is anisotropic, so its first norm
        # (weighted jet here) cannot lose its first digit.
        if char==p-1:assert a
        pair.append(1 if char==1 else -1)
    print("actual depth-one rank-two weighted jets",n,p,norm,tuple(jet),tuple(pair),flush=True)
    return tuple(pair)

if __name__=="__main__":
    synthetic()
    for n,r,C in [(9,3,1),(25,3,31),(49,3,1),(81,3,1),(225,8,2187)]:
        main(n,r,C)
    assert [two_contact_anchor(2025,p) for p in (17,19,151)]==[(1,-1),(1,1),(-1,-1)]
