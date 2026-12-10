#!/usr/bin/env python3
"""Exact near-capacity split cuts: one-root quotient and quadratic trace."""
from argparse import ArgumentParser
from hashlib import sha256
from math import comb,gcd,lcm,prod
from random import Random

from flint import fmpz,fmpz_poly,fmpz_mod_poly_ctx,nmod_poly,fmpz_mat
from sympy import nextprime, primerange


LINEAR={
    9:(67,3605367807809438808627598963),
    11:(5,11,107,20149,430343,29398310846207096903147),
    13:(29,43,59,62447571017597,489449745520013907365300657),
    15:(179,21101,94823903,2488670906166670413641278421491825617522277),
    17:(37,1452160583,14603255695156141251508291472414410733142792657392357),
    19:(41,3280926659,841021272260163991,22889332055809288186749356805661906031739701),
    25:(53,167,1931,2434967,2216311804870801939670078134836904922340209052446687401002885534125015008892633442108776557),
    29:(61,78511,2592983,5858263,2838888822792587172263337378836414951296901239467912895136884036262797761735830949096555830335768078637),
}


def linear():
    checks=0
    for f,ps in LINEAR.items():
        b=2*f+2
        D=lcm(*range(1,b+1))
        C=fmpz_poly([D//(j+1) for j in range(b)])
        r=abs(int(C(-b)))
        N=r//gcd(r,D)
        assert prod(ps)==N and all(fmpz(p).is_prime() for p in ps)
        for p in ps:
            if p<=b:
                continue
            M=fmpz_mod_poly_ctx(p)
            x=M.gen()
            P=M([b*pow(j,-1,p)%p for j in range(1,b+1)])
            W,rem=divmod(P,x+b)
            assert rem==0 and W.degree()==2*f and W[0]==1
            # Every factor in the alleged union has degree f. A nonzero
            # remainder is an exact obstruction, no factoring of W needed.
            v=x
            for j in range(f):
                v=v.pow_mod(p,W)
            assert v!=x
            checks+=1
        print("linear quotient all q excluded for b,f",b,f,
              "; numerator bits",N.bit_length())
    print("large-prime Frobenius obstructions:",checks)


def centered_rows(b,coeff):
    """Reduce b^w X^-w A(X) to E(Z)+X O(Z), Z=X+b/X."""
    assert b%2 and len(coeff)==b
    w=(b-1)//2
    z=fmpz_poly([0,1])
    es=[fmpz_poly([1])]
    os=[fmpz_poly([])]
    for _ in range(w):
        es.append(-b*os[-1])
        os.append(es[-2]+z*os[-1])
    E,O=fmpz_poly([]),fmpz_poly([])
    for j,a in enumerate(coeff):
        if j>=w:
            E+=a*b**w*es[j-w]
            O+=a*b**w*os[j-w]
        else:
            k=w-j
            E+=a*b**(w-k)*(es[k]+z*os[k])
            O-=a*b**(w-k)*os[k]
    return E,O


def rows(b):
    D=lcm(*range(1,b+1))
    return centered_rows(b,[D//(j+1) for j in range(b)])


def independent_rows():
    r=Random(20261210)
    tests=0
    for b in (7,17,21,33,49,65):
        D=lcm(*range(1,b+1))
        c=[D//(j+1) for j in range(b)]
        A=fmpz_poly(c)
        E,O=centered_rows(b,c)
        assert E.degree()<=(b-1)//2 and O.degree()<(b-1)//2
        x=fmpz_poly([0,1])
        # A doubled degree verifies the inverse monomial orientation with
        # integer Euclidean division (the quadratic divisor is monic).
        for _ in range(12):
            z=r.randrange(-5,8)
            Q=x*x-z*x+b
            expected=(b**((b-1)//2)*A)%Q
            have=(x**((b-1)//2)*(E(z)+x*O(z)))%Q
            assert expected==have
            tests+=1
        assert E.resultant(O)!=0
        A=(x*x-3*x+b)*(x+2)**(b-3)
        E,O=centered_rows(b,list(map(int,A.coeffs())))
        assert E(3)==O(3)==0
    print("independent centered quadratic controls:",tests)


def exterior_value(b,f,M,with_derivative=False):
    """det(1 - wedge^f(C_b)) modulo composite M, no factorization.

    Requires every 1..N to be invertible, N=binomial(b-1,f).
    """
    dim=comb(b-1,f)
    T=fmpz_mod_poly_ctx(M)
    inv=[0]+[pow(j,-1,M) for j in range(1,max(dim,f)+1)]
    B=T([b*pow(j,-1,M)%M for j in range(b,0,-1)])
    need=f*dim
    v=(-B.derivative()*B.inverse_series_trunc(need)).truncate(need)
    if M.bit_length()>4096:
        # Large exact-reconstruction moduli: GMP rather than Python ints
        # for the many coefficient-level Newton products.
        M=fmpz(M)
        trace=[fmpz(0)]+[fmpz(int(c)) for c in v.coeffs()]
        inv=list(map(fmpz,inv))
    else:
        trace=[0]+list(map(int,v.coeffs()))
    trace +=[0]*(need+1-len(trace))
    S=[0]
    for k in range(1,dim+1):
        es=[1]
        ss=[0]+[trace[k*j] if j%2 else -trace[k*j] for j in range(1,f+1)]
        for l in range(1,f+1):
            es.append(sum(es[l-j]*ss[j] for j in range(1,l+1))*inv[l]%M)
        S.append(-es[-1]*inv[k]%M)
    S=T(S)
    F=T.one()
    n=1
    while n<=dim:
        q=min(2*n,dim+1)
        log=(F.derivative()*F.inverse_series_trunc(q-1)).truncate(q-1).integral()
        F=(F*(1+S.truncate(q)-log)).truncate(q)
        n=q
    assert F[0]==1 and (F.derivative()-S.derivative()*F).truncate(dim)==0
    value=int(F(1))
    return (value,int(F.derivative()(1))) if with_derivative else value


def independent_exterior():
    from itertools import combinations
    from sympy import Matrix
    for b in (5,7,9):
        d=b-1
        p=101
        for f in range(1,d+1):
            M=p*p
            X=[b*pow(j,-1,M)%M for j in range(1,b+1)]
            C=Matrix(d,d,lambda i,j: ((1 if i==j+1 else 0) if j<d-1 else -X[i]))
            T=list(combinations(range(d),f))
            A=Matrix(len(T),len(T),
                     lambda i,j: int(i==j)-C.extract(T[i],T[j]).det())
            # Use independent finite-ring determinant via the exact dense matrix.
            assert exterior_value(b,f,M)==int(fmpz_mat([list(map(int,row)) for row in A.tolist()]).det())%M
    print("independent exterior determinant comparisons:",4+6+8)


def quadratic(b):
    f=(b-3)//2
    assert f%2 and f>=3
    E,O=rows(b)
    N=abs(int(E.resultant(O)))
    assert N
    dim=comb(b-1,f)
    M=N
    removed=[]
    for p in primerange(2,min(dim,M)+1):
        if M%p:
            continue
        v=0
        while M%p==0:
            M//=p
            v+=1
        removed.append((int(p),v))
        if p>b:
            # Necessary that the actual leading polynomial contains TWO
            # degree-f irreducibles with constant -1.
            H=nmod_poly([b*pow(j,-1,p)%p for j in range(1,b+1)],p)
            act=[g for g,e in H.factor()[1] if g.degree()==f and g[0]==p-1]
            assert len(act)<2
    v=exterior_value(b,f,M) if M>1 else 0
    g=gcd(v,M)
    assert g==1
    sha=sha256(M.to_bytes((M.bit_length()+7)//8,"big")).hexdigest()
    print(f"quadratic quotient all q excluded: b={b}, f={f}, "
          f"dim={dim}, trace degrees={E.degree()},{O.degree()}, "
          f"M bits={M.bit_length()}, gcd={g}, removed={removed}, sha256={sha}")


def compact_entry_bound(b,f):
    """L1 row bounds on the compact integer determinant and its derivative."""
    from itertools import combinations
    d=b-1
    D=lcm(*range(1,b+1))
    bound=[]
    derivative=[]
    for s0 in combinations(range(1,d),f-1):
        bottom=(0,)+s0
        shift=d-1-bottom[-1]
        T=tuple(j+shift+1 for j in bottom[:-1])
        entries={bottom:-D}
        dels={bottom:-D*(shift+1)}
        for i in range(d):
            if i in T:
                continue
            S=tuple(sorted(T+(i,)))
            lo=S[0]
            normalized=tuple(x-lo for x in S)
            z=(-1)**sum(t>i for t in T)*(-D*b//(i+1))
            entries[normalized]=entries.get(normalized,0)+z
            dels[normalized]=dels.get(normalized,0)+z*lo
        bound.append(max(1,sum(abs(v) for v in entries.values())))
        derivative.append(sum(abs(v) for v in dels.values()))
    A=prod(bound)
    return max(A,sum(d*(A//bnd) for d,bnd in zip(derivative,bound))),D,len(bound)


def band17_mid_orders():
    """Exact (not a factorization of a huge trace resultant) compact cut."""
    b=17
    for f in (3,5):
        N=comb(b-1,f)
        cap,D,c=compact_entry_bound(b,f)
        assert c==comb(b-2,f-1)
        # Recover both integers by CRT with certified small prime powers.
        # Chunking the bound avoids polynomials over one 40,000-bit modulus.
        prime=N
        mod=1
        x=y=0
        chunks=0
        while mod<=2*cap:
            prime=int(nextprime(prime))
            assert prime>N>b and fmpz(prime).is_prime()
            chunk=prime**max(1,769//(prime.bit_length()-1))
            val,der=exterior_value(b,f,chunk,True)
            scale=pow(D,c,chunk)
            inv=pow(mod,-1,chunk)
            x+=mod*((val*scale-x)*inv%chunk)
            y+=mod*(((N*val-der)*scale-y)*inv%chunk)
            mod*=chunk
            chunks+=1
        assert mod>2*cap
        A=min(x,mod-x)
        B=min(y,mod-y)
        assert 0<A<=cap and B<=cap
        R=gcd(A,B)
        for q in primerange(2,b+1):
            while R%q==0:
                R//=q
        assert R==1
        print("all-q Band 17 compact order",f,"dim",N,c,
              "mod bits",mod.bit_length(),"CRT chunks",chunks,"det bits",A.bit_length(),B.bit_length(),
              "rough gcd",R)


def main():
    ap=ArgumentParser()
    ap.add_argument("--big-quadratic",action="store_true")
    ap.add_argument("--band17-all",action="store_true")
    args=ap.parse_args()
    linear()
    independent_rows()
    # Small dense comparisons are deliberately separate; use just b=5,7 by default.
    # The b=9 dense wedge-4 control has dimension 70.
    independent_exterior()
    quadratic(17)
    if args.big_quadratic:
        quadratic(21)
    if args.band17_all:
        band17_mid_orders()
    b,p=49,528811
    E,O=rows(b)
    assert int(E.resultant(O))%p==448345
    print("strict Q3 quadratic trace obstruction: q=5107 p=528811 b=49 f=23")


if __name__=="__main__":
    main()
