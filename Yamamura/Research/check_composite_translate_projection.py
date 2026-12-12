#!/usr/bin/env python3
"""Exact composite Q3 translation certificates and split-prime exclusions."""
import argparse
from fractions import Fraction
from math import gcd, prod
from flint import fmpz, fmpz_poly, nmod_poly
from sympy import divisors, factorint, isprime, mobius, primerange


def valuation(n, p):
    assert n
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def character(x, p):
    assert x % p
    return int(pow(x % p, (p-1)//2, p) != 1)


def top_power(n, p):
    P = 1
    while P*p <= n:
        P *= p
    return P


def normalized_eval(n, p, x, precision, clear_power):
    """Directly evaluate p^h F_n at the split Teichmuller root."""
    mod = p**precision
    y = pow(x, p**(precision-1), mod)
    z, value = 1, clear_power
    for j in range(1,n+1):
        z = z*y % mod
        pv = p**valuation(j,p)
        if clear_power//pv < mod:
            value = (value+(clear_power//pv)*z*pow(j//pv,-1,mod)) % mod
    return value


def point_order(x,p):
    d=p-1
    for r in factorint(d):
        while d % r == 0 and pow(x,d//r,p)==1:
            d//=r
    return d


def projector(d):
    G=[g for g in range(1,d) if gcd(g,d)==1]
    two=[g for g in G if g*g%d==1]
    shifts=two[:]
    generators=[]
    for r in factorint(len(G)):
        if r == 2:
            continue
        gens=[g for g in G if g!=1 and pow(g,r,d)==1]
        assert len(gens)==r-1  # odd Sylow is cyclic for each tested conductor
        generators.append(gens[0])
        shifts += [gens[0]*g%d for g in shifts]
    assert len(set(shifts))==len(shifts)
    return G,two,generators,shifts


def check_projector(d):
    G,two,gens,S=projector(d)
    checks=0
    for h in G:
        if h == 1:
            continue
        H={1}
        z=h
        while z!=1:
            H.add(z); z=z*h%d
        for x in G:
            coset={x*g%d for g in H}
            assert len(coset.intersection(S))%2==0
            checks += 1
    if d==21:
        assert len(two)==4 and len(gens)==1
        # One order-two difference misses a second inertia direction.
        H={1,8}
        assert len(H.intersection({1,20})) == 1
        # Three separate differences along all involutions are identically zero.
        support={1}
        for h in (8,13,20):
            support.symmetric_difference_update({h*g%d for g in support})
        assert not support and len(S)==8
    return checks


def local_word(n,p,d,known):
    P=top_power(n,p)
    b=n//P
    X=nmod_poly([0,1],p)
    K=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
    C=K.gcd(X.pow_mod(n,K)-1)
    if not C(1):
        C//=X-1
    expected=prod((X-r for r in known),start=nmod_poly([1],p))
    assert C==expected and len(known)==2 and n%p and P>1
    depths={}
    for x in known:
        v=normalized_eval(n,p,x,2,P)
        assert v and v%p==0 and pow(x,n,p)==1
        depths[x]=v//p
    quotient,remainder=divmod(X.pow_mod(n,(X-1)*C*K)-1,(X-1)*C)
    assert not remainder
    regular=(int(K.resultant(quotient)) *
             pow(int(K.leading_coefficient()),n-1-C.degree()-quotient.degree(),p) *
             pow(int(C[0]),-1,p))%p
    unit=pow(regular,P,p)*prod(depths.values())%p
    assert not character(unit,p)
    marked={x for x in known if point_order(x,p)==d}
    def u(x):
        if x in depths:
            return depths[x]
        z=pow(x,P,p)
        return z*int(K(z))%p
    def bit(j):
        ji=pow(j,-1,d)
        return sum((int(p%4==3 and pow(x,j,p) in marked)
                    +character(u(pow(x,j,p)),p)
                    +character(u(pow(x,ji,p)),p)) for x in marked)%2
    _,_,_,shifts=projector(d)
    bits=tuple(map(bit,shifts))
    assert sum(bits)%2
    return tuple(depths.values()),regular,unit,tuple(shifts),bits


def product_tree(xs):
    if len(xs)<2:
        return fmpz(xs[0] if xs else 1)
    k=len(xs)//2
    return product_tree(xs[:k])*product_tree(xs[k:])


def cyclo(d, X):
    a=b=X**0
    for k in divisors(d):
        m=mobius(d//k)
        if m==1:
            a*=X**k-1
        elif m==-1:
            b*=X**k-1
    return a//b


def below_split(n,d,p0):
    """All unramified split candidates through the degree, not a panel."""
    rows=[]
    count=0
    for p in primerange(3,n+1):
        if p%d!=1:
            continue
        count+=1
        P=top_power(n,p)
        H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,n//P+1)],p)
        X=nmod_poly([0,1],p)
        f=cyclo(d,X)
        co=f.gcd(H)
        if co.degree()>0:
            rows.append((p,co.degree()))
    assert rows==[(p0,1)]
    # These particular ramified places are already units at residue precision.
    # The paper proof handles all the others for any odd square.
    for p,s in factorint(d).items():
        tame=d//p**s
        X=nmod_poly([0,1],p)
        H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,n//top_power(n,p)+1)],p)
        assert H.gcd(cyclo(tame,X)).degree()==0
    return count


def norm_screen(n,d,cutoff):
    L=int(product_tree([top_power(n,p) for p in primerange(2,n+1)]))
    A=[0]*d
    A[0]=L
    for j in range(1,n+1):
        A[j%d]+=L//j
    N=cyclo(d,fmpz_poly([0,1])).resultant(fmpz_poly(A))
    assert N
    ps=[p for p in primerange(n+1,cutoff+1) if p%d==1]
    return int(N.gcd(product_tree(ps))),len(ps)


def isolate(n,p,d,x,digit):
    assert isprime(p) and p>n and pow(x,n,p)==1 and point_order(x,p)==d
    X=nmod_poly([0,1],p)
    inv=[0,1]
    for j in range(2,n+1):
        inv.append(-(p//j)*inv[p%j]%p)
    F=nmod_poly([1]+inv[1:],p)
    C=F.gcd(X.pow_mod(n,F)-1)
    if not C(1):
        C//=X-1
    assert C==X-x
    assert normalized_eval(n,p,x,2,1)==p*digit
    def b(j):
        ji=pow(j,-1,d)
        u=lambda z: digit if z==x else int(F(z))
        return (int(p%4==3 and pow(x,j,p)==x)
                +character(u(pow(x,j,p)),p)
                +character(u(pow(x,ji,p)),p))%2
    _,_,_,shifts=projector(d)
    assert sum(map(b,shifts))%2
    return tuple(map(b,shifts))


def quotient_dimension(d):
    """Independent F2 rank of the full space generated by invariant words."""
    G=[j for j in range(1,d) if gcd(j,d)==1]
    index={g:i for i,g in enumerate(G)}
    pivots={}
    for r in factorint(len(G)):
        for h in G:
            if h==1 or pow(h,r,d)!=1:
                continue
            H={pow(h,j,d) for j in range(r)}
            for x in G:
                row=sum(1<<index[x*j%d] for j in H)
                while row:
                    k=row.bit_length()-1
                    if k not in pivots:
                        pivots[k]=row
                        break
                    row^=pivots[k]
    return len(G)-len(pivots)


def ternary_harmonic_tree():
    """Finite front for H_n divisible by 3; recurrence is in the note."""
    good={2,7,22}
    candidates={1,2}|{3*m+r for m in good for r in range(3)}
    observed=set()
    for n in sorted(candidates):
        H=sum(Fraction(1,j) for j in range(1,n+1))
        if H.numerator%3==0:
            observed.add(n)
            assert H.denominator%3 and H.numerator%9
    assert observed==good
    return len(candidates)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--norm-screen',action='store_true')
    args=parser.parse_args()
    for n in (53361,56169):
        M=1<<(n.bit_length()-1)
        assert 6*M<=4*n<7*M
    assert local_word(53361,43,21,(35,15)) == (
        (36,41),21,36,(1,8,13,20,4,11,10,17),(1,0,0,0,1,1,0,0))
    assert local_word(56169,1423,79,(1205,1054)) == (
        (905,243),1349,1141,(1,78,23,56,8,71,26,53),(1,0,0,1,0,0,0,1))
    print('all split primes below degree:',
          below_split(53361,21,43),below_split(56169,79,1423),flush=True)
    print('split companion 1805203 is isolated at 231^2, word',
          isolate(53361,1805203,21,397466,1077195),flush=True)
    X=nmod_poly([0,1],19)
    P=top_power(56169,19)
    H=nmod_poly([0]+[pow(j,-1,19) for j in range(1,56169//P+1)],19)
    assert H.gcd(X.pow_mod(56169,H)-1)==X-5
    assert normalized_eval(56169,19,5,2,P)==19*6
    print('independent rational odd valuation at 237^2: p=19',flush=True)
    print('coset cancellations, ternary front:',
          check_projector(21)+check_projector(79),ternary_harmonic_tree(),flush=True)
    dims={d:quotient_dimension(d) for d in (21,35,63,79,711)}
    assert dims=={21:2,35:4,63:0,79:24,711:0}
    print('exact maximal-filter quotient dimensions:',dims,flush=True)
    if args.norm_screen:
        assert norm_screen(53361,21,10_000_000)==(1805203,54825)
        assert norm_screen(56169,79,10_000_000)==(1,8456)
        print('all split companion candidates through 10^7 tested in both conductors')
