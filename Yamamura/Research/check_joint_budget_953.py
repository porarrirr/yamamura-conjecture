"""Union screen for the two orientation budgets at the actual 953²."""
from itertools import product
from math import gcd, isqrt, lcm, prod
from sympy import isprime, primerange
from flint import fmpz_poly, nmod_poly


def harmonic_row(p,n):
    P=p
    while P*p<=n:
        P*=p
    b=n//P
    return b,nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)


def union_screen():
    q,p=953,1907
    n=q*q
    M=1<<(n.bit_length()-1)
    assert isprime(q) and isprime(p) and q%24==17 and 16*n//M==27
    cnt=[0,0]
    hits=[]
    for ell in primerange(3,n+1):
        if ell==q or ell%8==1:
            continue
        marked=ell%8 in (3,5)
        if pow(ell,238 if marked else 119,q)!=1:
            continue
        e=next(f for f in (1,2,7,14,17,34,119,238) if pow(ell,f,q)==1)
        b,H=harmonic_row(ell,n)
        if b-1<e:
            continue
        cnt[not marked]+=1
        X=nmod_poly([0,1],ell)
        D=H.gcd(X.pow_mod(n,H)-1)
        if D(1)==0:
            D//=X-1
        if D.degree():
            hits.append((ell,D))
    assert cnt[0]==215
    X=nmod_poly([0,1],p)
    assert hits==[(p,(X-1461)*(X-1094))]
    # Independent literal folding for pF_n modulo p². Only the
    # p-divisible denominator terms need their full inverses mod p².
    m=p*p
    inv=[0]+[pow(j,-1,p) for j in range(1,p)]
    a=[p]+[0]*(q-1)
    for i in range(1,n+1):
        a[i%q]+=p*inv[i%p] if i%p else pow(i//p,-1,m)
    data=[]
    for root,j in [(1461,699),(1094,384)]:
        w=pow(root,p,m)
        assert pow(w,q,m)==1 and pow(4,j,p)==root
        z=0
        for v in reversed(a):
            z=(z*w+v)%m
        assert z%p==0
        data.append((z//p,pow(j,(q-1)//2,q)))
    assert data==[(551,1),(404,q-1)]
    print("953² union screen",cnt,"only p=1907",data,flush=True)


def ledger():
    N=[3,5,7]
    completions=set()
    for r,s,a,b,c,d,h,j in product(N,N,*(range(2) for _ in range(6))):
        if r**a*s**b%8!=7 or r**c*s**d%8!=7:
            continue
        if ((r in (3,5))*h+(s in (3,5))*j)%2!=1:
            continue
        assert (a,b)==(c,d)
        completions.add(tuple(sorted(((r,a,h),(s,b,j)))))
    assert all(z[0][1]==z[1][1]==1 or
               (z[0][1]==0 and z[1][:2]==(7,1)) for z in completions)
    print("two-site ledgers",sorted(completions),flush=True)
    # Abstract local depths show that the three-site lower bound is
    # sharp at the aggregate ledger level, even with the mod-32 bit.
    # Rows (r mod16, a,b,c,d); first row is the actual 1907 shape.
    rows=((3,1,1,0,0),(3,1,0,0,1),(5,1,0,0,3),(7,1,0,1,0))
    gp=prod(r**min(a+c,b+d) for r,a,b,c,d in rows)
    gm=prod(r**min(b+c,a+d) for r,a,b,c,d in rows)
    root=prod(r**((a+b+c+d)//2) for r,a,b,c,d in rows)
    assert gp%8==gm%8==5 and root%16==7
    assert all((a+b)%2==(c+d)%2==1 for r,a,b,c,d in rows[1:])
    print("abstract three-site completion matches the full root residue",flush=True)


def even_marked_screen(q, expected):
    n=q*q
    odd=(q-1)//((q-1)&-(q-1))
    assert isprime(q) and isprime(odd)
    trials=0
    for p in primerange(3,n+1):
        if p%8 not in (3,5) or pow(p,2*odd,q)!=1 or pow(p,odd,q)==1:
            continue
        f=2 if p%q==q-1 else 2*odd
        b,H=harmonic_row(p,n)
        if b-1<f:
            continue
        X=nmod_poly([0,1],p)
        D=H.gcd(X.pow_mod(n,H)-1)
        if D(1)==0:
            D//=X-1
        assert D.degree()==0
        trials+=1
    assert trials==expected
    print(q,"bounded even marked sector: absent (",trials,"gcds )",flush=True)


def square_model():
    """Regression against extending the ledger to a general nonsquare proof."""
    a,b,c,d=(2051,10),(4839,430),(8611,98),(4839,62)
    def mul(A,B):
        x,y=A
        z,w=B
        return x*z+41*y*w,x*w+y*z
    def conj(A):
        x,y=A
        return x,-y
    def norm(A):
        x,y=A
        return x*x-41*y*y
    P=[norm(E) for E in (a,b,c,d)]
    assert P==[4202501,15835021,73755557,23258317]
    assert all(p%1681==1 and p%8==5 and
               all(p%i for i in range(2,isqrt(p)+1)) for p in P)
    u=mul(c,d)
    A=mul(mul(a,conj(b)),mul(u,u))
    B=mul(a,b)
    assert tuple(norm(H)%32 for H in (A,B))==(1,1)
    q=41
    n=q*q
    L=lcm(*range(1,n+1))
    actual=fmpz_poly([L%32]+[(L//j)%32 for j in range(1,n+1)])
    Phi1=fmpz_poly([1]*q)
    Phi2=fmpz_poly([int(j%q==0) for j in range(n-q+1)])
    assert tuple(int(Phi.resultant(actual%Phi)%32) for Phi in (Phi1,Phi2))==(1,1)
    assert (gcd(*mul(A,B)),gcd(*mul(conj(A),B)))==(P[1],P[0])
    assert norm(mul(A,B))==prod(P)**2 and prod(P)%32==1
    assert all(tuple((x+y*s)%8 for s in (3,-3))==out
               for (x,y),out in ((A,(5,5)),(B,(1,1))))
    print("four-prime synthetic model preserves both individual mod-32 residues",flush=True)


if __name__=="__main__":
    union_screen()
    ledger()
    square_model()
    even_marked_screen(113,3)
    even_marked_screen(233,14)
