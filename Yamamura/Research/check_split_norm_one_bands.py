"""Exact short-harmonic compound certificates for split prime-square collisions."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, gcd, isqrt, lcm, prod
from flint import fmpz_mat, nmod_poly
from sympy import factorint


def terms(b,S):
    m=b-1
    fixed=tuple(j+1 for j in S[:-1])
    for i in range(m):
        if i not in fixed:
            parity=sum(j>i for j in fixed)%2
            yield tuple(sorted(fixed+(i,))), (-1)**parity, i


def dense_compound(b,k,target,D):
    m=b-1
    subsets=list(combinations(range(m),k))
    where={S:j for j,S in enumerate(subsets)}
    W=fmpz_mat(len(subsets),len(subsets))
    for j,S in enumerate(subsets):
        if S[-1]<m-1:
            W[where[tuple(i+1 for i in S)],j]=D**k
        else:
            for T,sign,i in terms(b,S):
                W[where[T],j]=sign*(-D*b//(i+1))*D**(k-1)
        W[j,j]-=D**k*target
    return abs(int(W.det()))


def compact_matrix(b,k,target,derivative=False):
    """Clear D once per terminal equation, never D^k per exterior row."""
    m=b-1
    D=lcm(*range(1,b+1))
    bottom=list((0,)+S for S in combinations(range(1,m),k-1))
    idx={S:j for j,S in enumerate(bottom)}
    M=fmpz_mat(len(bottom),len(bottom))
    eta=lambda e: (e*target**(e-1) if e else 0) if derivative else target**e
    for j,S in enumerate(bottom):
        shift=m-1-S[-1]
        top=tuple(i+shift for i in S)
        M[j,j]-=D*eta(shift+1)
        for T,sign,i in terms(b,top):
            key=tuple(r-T[0] for r in T)
            kidx=idx[key]
            M[j,kidx]+=sign*(-D*b//(i+1))*eta(T[0])
    return M,D


@lru_cache(maxsize=None)
def compact_invariant(b,k,target,cross=False):
    M,D=compact_matrix(b,k,target)
    v=abs(int(M.det()))
    m=b-1
    if cross:
        assert v*D**(k*comb(m,k)-M.nrows())                ==dense_compound(b,k,target,D)
    return v,M.nrows()


@lru_cache(maxsize=None)
def derivative_cut(b,k,target):
    M,D=compact_matrix(b,k,target)
    Mp,_=compact_matrix(b,k,target,derivative=True)
    det=M.det()
    assert det
    sol=M.solve(Mp)
    value=det*sum(sol[i,i] for i in range(M.nrows()))
    assert value.denominator==1
    return abs(int(value)),M.nrows()


def product_one_cut(b,k,cross=False):
    m=b-1
    target=(-1)**m*b
    if k==m:
        return abs(target-1),1
    if k<=m-k:
        return compact_invariant(b,k,1,cross)
    return compact_invariant(b,m-k,target,cross)


def rough(x,b):
    assert x>0
    D=factorial(b)
    while (g:=gcd(x,D))!=1:
        x//=g
    return x


def prime_trial(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))


@lru_cache(maxsize=None)
def prime_certified(n):
    if n<=10**8:
        return prime_trial(n)
    # Factorization discovery is not trusted: prove the factors recursively
    # and verify a Lucas certificate for the full factorization of n-1.
    fs={int(p):int(e) for p,e in factorint(n-1,limit=100000).items()}
    if prod(p**e for p,e in fs.items()) != n-1 or not all(
        p<n and prime_certified(p) for p in fs
    ):
        return False
    return any(pow(a,n-1,n)==1 and all(
        gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in fs
    ) for a in range(2,min(n,500)))


def exact_modular_rejection(b,f,p):
    """No possible degree-f pair at this probe (or expose a residual case)."""
    if not prime_certified(p):
        return "unresolved factor"
    F=nmod_poly([b*pow(i+1,-1,p)%p for i in range(b)],p)
    lead,fs=F.factor()
    X=nmod_poly([0,1],p)
    reconstru=nmod_poly([int(lead)],p)
    for g,mult in fs:
        reconstru*=g**mult
        d=g.degree()
        assert X.pow_mod(p**d,g)==X%g
        for r in factorint(d):
            assert g.gcd(X.pow_mod(p**(d//r),g)-X)==1
    assert reconstru==F
    norm_one=[g for g,_ in fs if g.degree()==f and g[0]==(-1)**f%p]
    if len(norm_one)<2:
        return "fewer than two norm-one degree-f factors"
    return "harmonic pair survives"


def strict_split_control():
    q,p,f,k,b=1291,135119,5,20,12
    n=q*q
    assert prime_trial(q) and prime_trial(p)
    assert 6*2**k<=4*n<7*2**k
    assert b*p<=n<(b+1)*p and n<p*p and 2*f<=b-1<p
    assert pow(p,f,n)==1 and p%q!=1
    F=nmod_poly([b*pow(j+1,-1,p)%p for j in range(b)],p)
    X=nmod_poly([0,1],p)
    g_q=F.gcd(X.pow_mod(q,F)-1)
    g_q2=F.gcd(X.pow_mod(n,F)-1)
    assert g_q==1 and g_q2==1
    print("strict Q3 genuinely split arithmetic candidate eliminated:",q,n,p,b,f)


def scan(bmax,bmin=7,only_order=None):
    results=[]
    for b in range(bmin,bmax+1):
        complete=True
        for f in range(3,(b-1)//2+1,2):
            if only_order is not None and f!=only_order:
                continue
            if b-1==2*f:
                print("band",b,"order",f,"constant obstruction",flush=True)
                continue
            m=b-1
            k=min(2*f,m-2*f)
            if b>=15 and comb(m-1,f-1)<comb(m-1,k-1):
                A,d1=product_one_cut(b,f)
                B,d2=derivative_cut(b,f,1)
                method="value/derivative"
            elif b>=15 and k<=2:
                # Near saturation, the compact union cut alone is small.
                # Its prime factors are still checked by exact harmonic gcd.
                B,d2=product_one_cut(b,2*f)
                A,d1=0,0
                method="union only"
            else:
                A,d1=product_one_cut(b,f,cross=b<=10)
                B,d2=product_one_cut(b,2*f,cross=b<=10)
                method="joint products"
            assert A>0 or method=="union only"
            assert A!=0 or B!=0
            G=rough(gcd(A,B),b)
            fs=factorint(G,limit=100000)
            assert G==prod(p**e for p,e in fs.items())
            decisions=[]
            for z in fs:
                p=int(z)
                if not prime_certified(p):
                    complete=False
                    decisions.append((p,"unresolved factor"))
                elif A and A%(p*p)!=0:
                    decisions.append((p,"first determinant not p²-divisible"))
                else:
                    reason=exact_modular_rejection(b,f,p)
                    if reason=="harmonic pair survives":
                        # For f=3 or 5, Phi_f(p)=sum_{i<f} p^i. The
                        # exact factorization here can only eliminate p;
                        # larger unknown factors remain marked.
                        if f in (3,5,7):
                            Cf=sum(p**j for j in range(f))
                            ff=factorint(Cf,limit=100000)
                            if (Cf==prod(a**e for a,e in ff.items())
                                and all(e==1 and prime_certified(int(a))
                                        for a,e in ff.items())):
                                reason=f"Phi_{f}(p) squarefree: {dict(ff)}"
                    if reason in ("harmonic pair survives","unresolved factor"):
                        complete=False
                    decisions.append((p,reason))
            print("band",b,"order",f,method,"dims",d1,d2,"bits",A.bit_length(),B.bit_length(),
                  "rough",dict(fs),decisions,flush=True)
        results.append((b,complete))
    print("excluded bands for the requested order scope:", [b for b,ok in results if ok])
    return results


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--bmax",type=int,default=16)
    parser.add_argument("--bmin",type=int,default=7)
    parser.add_argument("--only-order",type=int)
    args=parser.parse_args()
    strict_split_control()
    scan(args.bmax,args.bmin,args.only_order)
