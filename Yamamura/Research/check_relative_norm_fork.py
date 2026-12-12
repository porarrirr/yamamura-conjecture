#!/usr/bin/env python3
"""Exact constant-one certificates at 237² and a large tower exponent."""
from argparse import ArgumentParser
from math import gcd, prod
from flint import fmpz_poly, nmod_poly
from sympy import divisors, isprime, mobius, primerange

N,Q,P,D = 56169,79,1423,711
WITNESSES = ((129403,51852,101097),(238897,218336,219382))
G = tuple(a for a in range(1,D) if gcd(a,D)==1)
LINES = tuple(sorted({tuple(sorted({1,h,h*h%D}))
                    for h in G if h!=1 and pow(h,3,D)==1}))
RESIDUES = tuple(sorted({a for line in LINES for a in line}))
STARTS = (5,2,5,4)
START_BITS = (
    (0,1,1,0,1,0,1,1,0,1,0,0,1,0,0,0),
    (1,1,1,1,0,0,0,1,0,0,0,0,1,0,0,1),
    (1,0,0,1,0,1,1,1,1,1,1,0,1,1,1,0),
    (0,1,1,1,1,1,0,0,0,1,1,0,0,0,0,0),
)


def vp(n,p):
    assert n
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v


def power(n,p):
    a=1
    while a*p<=n:
        a*=p
    return a


def bit(u,p):
    u=int(u)
    assert u%p
    return int(pow(u%p,(p-1)//2,p)!=1)


def cyclo(d,x):
    a=b=x**0
    for k in divisors(d):
        e=mobius(d//k)
        if e==1:
            a*=x**k-1
        elif e==-1:
            b*=x**k-1
    return a//b


def divide_digit(n,p,x):
    mod=p*p
    y=pow(x,p,mod)
    q=power(n,p)
    z,value=1,q%mod
    for j in range(1,n+1):
        z=z*y%mod
        pv=p**vp(j,p)
        a=q//pv
        if a<mod:
            value=(value+a*z*pow(j//pv,-1,mod))%mod
    assert value and not value%p
    return value//p


def harmonic(p,b):
    return nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)


def anchor_words():
    """Check both full good-prime resultants and anchored local contact data."""
    H=harmonic(P,N//P)
    X=nmod_poly([0,1],P)
    C=(X-1054)*(X-1205)
    assert H.gcd(X.pow_mod(N,H)-1)==C
    assert H(1)!=0
    assert divide_digit(N,P,1054)==243 and divide_digit(N,P,1205)==905
    assert regular(N)==1349 and bit(1349*905*243,P)==0
    k=prod(power(N,r)%P for r in primerange(2,N+1) if r!=P)%P
    assert bit(k,P)==1
    out=[self_data(P,1205,905,H)]
    for p,z,digit in WITNESSES:
        assert isprime(p) and p>N and p%D==1
        x=nmod_poly([0,1],p)
        inv=[0,1]
        for j in range(2,N+1):
            inv.append(-(p//j)*inv[p%j]%p)
        F=nmod_poly([1]+inv[1:],p)
        assert F.gcd(x.pow_mod(N,F)-1)==x-z and F(1)!=0
        assert divide_digit(N,p,z)==digit
        out.append(self_data(p,z,digit,F))
    return H,out


def self_data(p,z,digit,poly):
    assert pow(z,D,p)==1 and pow(z,D//3,p)!=1 and pow(z,D//79,p)!=1
    u={a:bit(digit if a==1 else int(poly(pow(z,a,p))),p) for a in G}
    b={a:(int(p%4==3 and a==1)+u[a]+u[pow(a,-1,D)])%2 for a in G}
    return p,u,b


def check_four(data):
    assert LINES==((1,55,181),(1,238,475),(1,292,655),(1,418,529))
    assert all(set(i).intersection(j)=={1} for i in LINES for j in LINES if i!=j)
    counts=[]
    for idx,J in enumerate(LINES):
        def co(a):
            return min(a*j%D for j in J)
        G0=tuple(sorted({co(a) for a in G}))
        shifts=[a for a in G0 if co(a*a%D)==1]
        for ell in (3,13):
            hits=[a for a in G0 if a!=1 and co(pow(a,ell,D))==1]
            assert len(hits)==ell-1
            h=hits[0]
            shifts += [co(h*s%D) for s in shifts]
        assert len(G0)==156 and len(shifts)==len(set(shifts))==16
        rows=[]
        for p,u,word in data:
            norm_u={x:sum(u[x*j%D] for j in J)%2 for x in G0}
            def b(j):
                return (int(p%4==3 and j==1)+norm_u[j]+norm_u[co(pow(j,-1,D))])%2
            for x in G0:
                assert b(x)==sum(word[x*j%D] for j in J)%2
            if p==P:
                assert tuple(b(co(STARTS[idx]*s%D)) for s in shifts)==START_BITS[idx]
                assert sum(START_BITS[idx])%2
            rows.append(tuple(sum(b(co(x*s%D)) for s in shifts)%2 for x in G0))
        residue=[x for x,t in zip(G0,zip(*rows)) if sum(t)%2]
        assert residue[0]==(7,1,1,2)[idx]
        k=G0.index(residue[0])
        assert tuple(row[k] for row in rows)==((0,1,0),(0,1,0),(0,0,1),(0,0,1))[idx]
        counts.append(len(residue))
    assert counts==[48,72,72,64]
    return counts


def check_mixed(H,u):
    y=pow(1205,9,P)
    assert pow(y,37,P)==1054
    U={g:sum(u[j] for j in G if j%Q==g)%2 for g in range(1,Q)}
    shifts=(1,78,23,56,8,71,26,53)
    def b(g):
        up=37*g%Q
        z=pow(y,pow(g,-1,Q),P)
        return (int(up==1)+U[up]+bit(243 if z==1054 else H(z),P))%2
    # L/P has bit 1; the degree-six upper norm is unaffected by its scalar.
    bits=tuple(1-b(4*h%Q) for h in shifts)
    assert bits==(0,1,1,0,1,1,0,1)
    return bits


def below():
    count={j:0 for j in RESIDUES}
    for p in primerange(3,N+1):
        r=p%D
        if r not in count:
            continue
        count[r]+=1
        g=harmonic(p,N//power(N,p)).gcd(cyclo(D,nmod_poly([0,1],p)))
        assert g.degree()==int(p==P)
    for p in (3,79):
        H=harmonic(p,N//power(N,p))
        assert H.gcd(cyclo(D//p**vp(D,p),nmod_poly([0,1],p))).degree()==0
    return count


def above(cutoff):
    L=prod(power(N,p) for p in primerange(2,N+1))
    folds=[0]*D
    folds[0]=L
    for j in range(1,N+1):
        folds[j%D]+=L//j
    f=cyclo(D,fmpz_poly([0,1]))
    A=(fmpz_poly(folds)%f).coeffs()
    ff=[int(c) for c in f.coeffs()]
    count={j:0 for j in RESIDUES}
    seen=[]
    for p in primerange(N+1,cutoff+1):
        r=p%D
        if r not in count:
            continue
        count[r]+=1
        g=nmod_poly([int(c%p) for c in A],p).gcd(nmod_poly(ff,p))
        if g.degree():
            seen.append((p,g.degree()))
    assert seen==[(v[0],1) for v in WITNESSES]
    return count


def regular(n):
    x=nmod_poly([0,1],P)
    K=nmod_poly([pow(j,-1,P) for j in range(1,40)],P)
    C=(x-1054)*(x-1205)
    D0=(x-1)*C
    mod=D0*K
    T=P*(P**35-1)
    assert P**35%Q==1 and vp(T,Q)==1 and T%(P-1)==0
    assert x.pow_mod(T,mod)==1
    R,rem=divmod(x.pow_mod(n%T,mod)-1,D0)
    assert not rem
    return int(K.resultant(R))*pow(int(K.leading_coefficient()),(n-3-R.degree())%(P-1),P)*pow(int(C[0]),-1,P)%P


def tower():
    # Top two visible bands are those at N, but the constant P vanishes.
    assert (divide_digit(N,P,1205)-1,divide_digit(N,P,1054)-1)==(904,242)
    assert 1349*904*242%P==639 and bit(639,P)==1
    # The representative interval check is exact, not based on logarithms.
    a,h=2438916,2935523
    n=9*Q**(2*a)
    M=1<<(n.bit_length()-1)
    assert 6*M<=4*n<7*M and n//P**(h-1)==N
    assert regular(n)==956 and bit(956*904*242,P)==1
    return a,h,n.bit_length()


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--screen',action='store_true')
    parser.add_argument('--tower',action='store_true')
    args=parser.parse_args()
    H,rows=anchor_words()
    print('four residual quotient word weights:',check_four(rows),flush=True)
    print('mixed projected word over conductor 79:',check_mixed(H,rows[0][1]),flush=True)
    print('below-degree exact split tests:',below(),flush=True)
    if args.screen:
        print('through 10^7:',above(10_000_000),flush=True)
    if args.tower:
        print('tower exponent, p-depth, degree bit length:',tower(),flush=True)
