#!/usr/bin/env python3
"""Exact moving-band support tests; Python 3.12.16, FLINT 0.9.0, SymPy 1.14.0."""
from argparse import ArgumentParser
from itertools import combinations
from math import comb, gcd, isqrt, lcm, prod
from time import monotonic
from flint import ctx, fmpz, fmpz_mat, fmpz_mod_poly_ctx, fmpz_poly, nmod_mat
from sympy import divisors, nextprime, primerange, primitive_root

ctx.threads=4

def lead(b,p):
    return fmpz_mod_poly_ctx(p)([b*pow(j,-1,p)%p for j in range(1,b+1)])

def chain_rows(b,k):
    """Compact row entries as coefficient times a power of the parameter."""
    d=b-1
    D=lcm(*range(1,b+1))
    bottom=[(0,)+s for s in combinations(range(1,d),k-1)]
    index={S:j for j,S in enumerate(bottom)}
    for j,S in enumerate(bottom):
        shift=d-S[-1]
        tail=tuple(x+shift for x in S[:-1])
        row={(j,shift):-D}
        for i in range(d):
            if i not in tail:
                U=tuple(sorted(tail+(i,)))
                z=U[0]
                key=index[tuple(x-z for x in U)],z
                sign=(-1)**(1+sum(x>i for x in tail))
                row[key]=row.get(key,0)+sign*(D*b//(i+1))
        yield row

def compact_matrix(b,k,t,p=None):
    n=comb(b-2,k-1)
    M=fmpz_mat(n,n) if p is None else nmod_mat(n,n,p)
    for i,row in enumerate(chain_rows(b,k)):
        for (j,z),a in row.items():
            M[i,j]+=a*(t**z if p is None else pow(t,z,p))
    return M

def compact_bound_at_one(b,k):
    rows,ders=[],[]
    for row in chain_rows(b,k):
        a,d={},{}
        for (j,z),c in row.items():
            a[j]=a.get(j,0)+c
            d[j]=d.get(j,0)+z*c
        rows.append(max(1,sum(map(abs,a.values()))))
        ders.append(sum(map(abs,d.values())))
    M=prod(rows)
    return max(M,sum(s*(M//a) for a,s in zip(rows,ders)))

def compound_at_one(b,k,mod,derivative=False):
    """Evaluate prod(1-T*eigenvalue) at 1, without the exterior matrix.

    The modular Newton sums and formal exponential use unit indices through
    max(b, binomial(b-1,k)); verify the final logarithmic derivative exactly.
    """
    N=comb(b-1,k)
    C=fmpz_mod_poly_ctx(mod)
    inv=[0]+[pow(j,-1,mod) for j in range(1,max(N,k)+1)]
    B=C([b*pow(j,-1,mod)%mod for j in range(b,0,-1)])
    up=N*k
    s=(-B.derivative()*B.inverse_series_trunc(up)).truncate(up)
    if mod.bit_length()>4096:
        ar=fmpz(mod)
        tr=[fmpz(0)]+[fmpz(int(u)) for u in s.coeffs()]
        inv=list(map(fmpz,inv))
    else:
        ar=mod
        tr=[0]+list(map(int,s.coeffs()))
    tr+=[0]*(up+1-len(tr))
    S=[0]
    for j in range(1,N+1):
        es=[1]
        h=[0]+[tr[j*l] if l%2 else -tr[j*l] for l in range(1,k+1)]
        for u in range(1,k+1):
            es.append(sum(es[u-l]*h[l] for l in range(1,u+1))*inv[u]%ar)
        S.append(-es[-1]*inv[j]%ar)
    S=C(S)
    F=C.one()
    n=1
    while n<=N:
        q=min(2*n,N+1)
        log=(F.derivative()*F.inverse_series_trunc(q-1)).truncate(q-1).integral()
        F=(F*(1+S.truncate(q)-log)).truncate(q)
        n=q
    assert F[0]==1 and (F.derivative()-S.derivative()*F).truncate(N)==0
    return (int(F(1)),int(F.derivative()(1))) if derivative else int(F(1))

def degree_nf(b,f,p):
    """GCD containing every degree-f norm-one orbit, no field factorization."""
    P=lead(b,p)
    x=P.context().gen()
    return P.gcd(x.pow_mod((p**f-1)//(p-1),P)-1).degree()

def derivative_cut(b,f):
    D=lcm(*range(1,b+1))
    N,c=comb(b-1,f),comb(b-2,f-1)
    cap=compact_bound_at_one(b,f)
    mod,x,y,p,chunks=1,0,0,max(N,b),0
    while mod<=2*cap:
        p=int(nextprime(p))
        assert fmpz(p).is_prime()
        chunk=p**max(1,1025//(p.bit_length()-1))
        v,w=compound_at_one(b,f,chunk,True)
        scale=pow(D,c,chunk)
        im=pow(mod,-1,chunk)
        x+=mod*((scale*v-x)*im%chunk)
        y+=mod*((scale*(N*v-w)-y)*im%chunk)
        mod*=chunk
        chunks+=1
    X,Y=min(x,mod-x),min(y,mod-y)
    assert 0<X<=cap and Y<=cap
    g=gcd(X,Y)
    for p in primerange(2,b+1):
        while g%p==0:
            g//=p
    return g,chunks

def pair_bands():
    table={(18,3):19**7,(18,5):19**27,(19,3):1,(19,5):1,(20,3):1}
    for (b,f),want in table.items():
        t=monotonic()
        g,c=derivative_cut(b,f)
        assert g==want
        if g!=1:
            assert fmpz(19).is_prime() and 19>b and degree_nf(b,f,19)<2*f
        print("derivative certificate",b,f,g,c,round(monotonic()-t,2),flush=True)
    for b,f,bits,primes in ((18,7,3521,(19,)),(19,7,18753,(67,263,373))):
        t=monotonic()
        c,N=b-1-2*f,comb(b-1,f)
        M=abs(int(compact_matrix(b,c,(-1)**(b-1)*b).det()))
        assert M>0
        removed=[]
        for p in primerange(2,N+1):
            if M%p!=0:
                continue
            while M%p==0:
                M//=p
            if p>b:
                assert degree_nf(b,f,int(p))<2*f
                removed.append(p)
        assert tuple(removed)==primes and M.bit_length()==bits
        assert gcd(M,compound_at_one(b,f,M))==1
        print("union certificate",b,f,tuple(removed),bits,round(monotonic()-t,2),flush=True)

def independent_determinants():
    ct=0
    for b in (4,5,7,9):
        m,D,p=b-1,lcm(*range(1,b+1)),101
        C=fmpz_mat(m,m)
        P=lead(b,p)
        for i in range(m-1):
            C[i+1,i]=1
        for i in range(m):
            C[i,m-1]=-int(P[i])
        for f in range(1,m+1):
            inds=list(combinations(range(m),f))
            W=fmpz_mat([[int(fmpz_mat([[C[i,j] for j in T] for i in S]).det())
                          for T in inds] for S in inds])
            for z in (1,(-1)**m*b,0,7):
                M=nmod_mat(W.nrows(),W.ncols(),[int(v)%p for v in W.entries()],p)
                for i in range(W.nrows()):
                    M[i,i]-=z
                E=int(M.det())
                v=int(compact_matrix(b,f,z,p).det())
                d=pow(D,comb(m-1,f-1),p)
                assert (v-d*E)%p==0 or (v+d*E)%p==0
                if z==1 and comb(m,f)<p:
                    a=compound_at_one(b,f,p)
                    assert E==(-1)**comb(m,f)*a%p
                ct+=1
    print("independent dense exterior comparisons",ct,flush=True)

def mixed_controls():
    cases=((3,105625,53,6,117,49,950625,3,[49,45,1],33),
           (7,16475481,67,40,539,15,807298569,4,[52,55,66,1],50))
    for q,A,p,b,d,eta,n,e,cs,unit in cases:
        assert n==A*q*q and isqrt(n)**2==n and n//p**e==b<p
        assert (p-1)%q and d%p and d%q**2==0 and n%d==0
        P=lead(b,p)
        C=P.context()
        g=C(cs)
        x=C.gen()
        assert P%g==0 and g.is_irreducible()
        assert x.pow_mod(d,g)==1
        for l,_ in fmpz(d).factor():
            assert x.pow_mod(d//int(l),g)!=1
        F=g.degree()
        assert (-1)**F*int(g[0])%p==eta!=1 and pow(eta,A,p)==1
        D=lcm(*range(1,b+1))
        c=comb(b-2,F-1)
        assert compact_matrix(b,F,eta,p).det()==0
        val=int(compact_matrix(b,F,1,p).det())*pow(D,-c,p)%p
        assert val in (unit,(-unit)%p) and unit!=0
        assert P.gcd(x.pow_mod(n,P)-1).degree()>P.gcd(x.pow_mod(n//q,P)-1).degree()
        print("actual mixed nonidentity eigenvalue",q,A,p,b,d,F,eta,n,flush=True)

def candidate_rows(A,q,B):
    """Every upper singular candidate for p>n/(B+1) under the given size bounds."""
    n=A*q*q
    assert q>B and n>=(B+1)**2
    g=int(primitive_root(q))
    for f in range(1,B):
        if (q-1)%f:
            continue
        for j in range(f):
            if gcd(j,f)!=1:
                continue
            a=pow(g,(q-1)//f*j,q)
            y=a+q*(-((a**f-1)//q)*pow(f*a**(f-1),-1,q)%q)
            assert pow(y,f,q*q)==1
            for t in range(A):
                p=y+t*q*q
                if p<=1 or p>n or (B+1)*p<=n or p==q:
                    continue
                assert p*p>n
                b=n//p
                if f<b and fmpz(p).is_prime():
                    yield p,b,f

def has_upper_support(A,q,p,b):
    n=A*q*q
    P=lead(b,p)
    x=P.context().gen()
    H=P.gcd(x.pow_mod(n,P)-1)
    G=P.gcd(x.pow_mod(n//q,P)-1)
    assert H%G==0
    return G.degree()<H.degree()

def small_direct_controls():
    checks=0
    for A in (1,9):
        for q in primerange(11,40):
            n=A*q*q
            B=9
            have={p for p,b,f in candidate_rows(A,int(q),B) if has_upper_support(A,q,p,b)}
            want=set()
            for p in primerange(n//(B+1)+1,n+1):
                if has_upper_support(A,q,int(p),n//p):
                    want.add(p)
                checks+=1
            assert have==want
    print("independent direct near-degree prime checks",checks,flush=True)

def ramified_A9():
    # For q>9, p=q has leading digit 9 and the q-part reduces to 1.
    D=lcm(*range(1,10))
    P=fmpz_poly([D//j for j in range(1,10)])
    x=fmpz_poly([0,1])
    factors=((x-1,7129,(7129,)),(x*x+x+1,3109591,(37,229,367)),
             (x**6+x**3+1,98481394090065580021,(98481394090065580021,)))
    for G,N,ps in factors:
        k=G.degree()
        columns=[((x**i*P)%G) for i in range(k)]
        M=fmpz_mat([[columns[j][i] for j in range(k)] for i in range(k)])
        assert int(M.det())==int(G.resultant(P))==N==prod(ps)
        assert all(fmpz(p).is_prime() for p in ps)
    assert int((x**9-1).resultant(P))==2183162551627607643400127379019
    print("ramified 9q^2 upper exceptional root primes",tuple(p for _,_,ps in factors for p in ps),flush=True)

def small_roots_direct(B):
    for A in (1,9):
        roots,checks=0,0
        support=[]
        for q in primerange(3,B+1):
            if A%q==0:
                continue
            n=A*q*q
            T=1<<(n.bit_length()-1)
            if not 6*T<=4*n<7*T:
                continue
            roots+=1
            for p in primerange(n//(B+1)+1,n+1):
                checks+=1
                pp=p
                while pp*p<=n:
                    pp*=p
                b=n//pp
                if b==1:
                    continue
                P=lead(b,p)
                x=P.context().gen()
                for k in divisors(A):
                    d=int(k)*q*q
                    e=d
                    while e%p==0:
                        e//=p
                    counts={}
                    for u in divisors(e):
                        counts[u]=P.gcd(x.pow_mod(int(u),P)-1).degree()-sum(
                            v for r,v in counts.items() if u%r==0)
                    if counts[e]:
                        support.append((q,p,b,d,e))
        print("small-root exact support",A,B,roots,checks,support,flush=True)
        if B==40:
            assert (roots,checks,support)==((3,162,[]) if A==1 else (3,1925,[]))

def scan(limit,B):
    for A in (1,9):
        roots=checks=0
        support=[]
        for q in primerange(B+1,limit):
            n=A*q*q
            dyadic=1<<(n.bit_length()-1)
            if not 6*dyadic<=4*n<7*dyadic:
                continue
            roots+=1
            for p,b,f in candidate_rows(A,int(q),B):
                checks+=1
                if has_upper_support(A,q,p,b):
                    support.append((q,p,b,f))
        print("strict third quarter upper support scan",A,limit,B,roots,checks,support,flush=True)
        if (limit,B)==(100000,20):
            assert (roots,checks,support)==((2112,105,[]) if A==1 else (2008,1399,[]))
        if (limit,B)==(1000000,40):
            assert (roots,checks,support)==((19325,1320,[]) if A==1 else (18340,14336,[]))
        if (limit,B)==(10000000,40):
            assert (roots,checks,support)==((133075,7599,[]) if A==1 else (145439,95792,[]))
        if (limit,B)==(1000000,200):
            assert (roots,checks,support)==((19317,2791,[]) if A==1 else (18333,25208,[]))

def main():
    ap=ArgumentParser()
    ap.add_argument("--pair-bands",action="store_true")
    ap.add_argument("--limit",type=int,default=100000)
    ap.add_argument("--bands",type=int,default=20)
    a=ap.parse_args()
    independent_determinants()
    mixed_controls()
    small_direct_controls()
    ramified_A9()
    scan(a.limit,a.bands)
    if a.bands<=40:
        small_roots_direct(a.bands)
    if a.pair_bands:
        pair_bands()

if __name__=="__main__":
    main()
