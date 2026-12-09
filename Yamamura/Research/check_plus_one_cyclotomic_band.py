"""Exact arithmetic controls for the plus-one primitive second-band route."""
from math import isqrt, prod
from sympy import factorint, mobius, divisors, primerange, n_order, legendre_symbol, Poly, symbols


def phi_value(r):
    num = den = 1
    for d in divisors(r):
        mu = int(mobius(r//d))
        if mu == 1:
            num *= (1 << d) + 1
        elif mu == -1:
            den *= (1 << d) + 1
    assert num % den == 0
    return num // den


def ceil_sqrt(n):
    return isqrt(n-1)+1


def hard(n):
    q=1 << (n.bit_length()-1)
    return 6*q <= 4*n < 7*q


def direct_resultant(n,p,q):
    # Reduction of q F_n computed coefficient by coefficient, independent
    # of the two-term compression. G_n is monic even degree for odd n.
    x=symbols('x')
    coeff=[q%p]
    for k in range(1,n+1):
        a=k; v=q
        while a%p==0:
            a//=p; v//=p
        coeff.append(v*pow(a,-1,p)%p)
    G=Poly.from_list([1]*n,x,modulus=p)
    A=Poly.from_list(coeff[::-1],x,modulus=p)
    return int(G.resultant(A))%p


def main():
    rs=[r for r in range(3,222,2) if all(k%4==1 and a==1 for k,a in factorint(r).items())]
    values={r:phi_value(r) for r in rs}
    assert all(v%8==3 for v in values.values())
    # Direct factorization on deliberately small cyclotomic values only.
    factored=0
    for r in rs:
        if r>65: continue
        fac=factorint(values[r]); assert prod(p**a for p,a in fac.items())==values[r]
        chosen=[p for p,a in fac.items() if p%8==3 and a%2]
        assert len(chosen)%2==1
        assert all(n_order(2,p)==2*r for p in chosen)
        factored+=1
    pool=[]
    for p in primerange(11,200001):
        if p%8!=3: continue
        r=int(n_order(2,p))//2
        if r<=1 or not all(k%4==1 and a==1 for k,a in factorint(r).items()): continue
        assert pow(2,r,p)==p-1 and (p-1)%(2*r)==0
        if r in values: assert values[r]%p==0
        pool.append((p,r))
    limit=100000; maxn=limit**2
    hits={}; triples=0; direct=[]
    for p,r in pool:
        q=p; e=1
        while 2*q<=maxn:
            lo=ceil_sqrt(2*q); hi=min(limit,isqrt(3*q-1))
            # Use direct square congruences rather than the cyclotomic criterion.
            for s in range(lo|1,hi+1,2):
                n=s*s
                if (n+1)%(2*r): continue
                b=(pow(2,n,p)+1)*pow(3,-1,p)%p
                assert b==pow(2,-1,p) and pow(b,(p-1)//2,p)==p-1
                triples+=1; hits.setdefault(s,[]).append((p,r,e))
                if n<=5000: direct.append((n,p,q))
            q*=p; e+=1
    # Also check nonsquare degrees, positive and negative congruence classes,
    # and p|n (normalization removes the factor n from the resultant).
    controls=set(direct)
    for p,r in pool:
        for q in (p,p*p):
            if q>500: continue
            for n in range(2*q+1,3*q,2):
                if n%4==1 and (n%p==0 or n%(2*r) in (1,2*r-1)):
                    controls.add((n,p,q))
    for n,p,q in sorted(controls):
        expected=pow(pow(2,-1,p),n-1,p)*(pow(2,n,p)+1)*pow(3,-1,p)%p
        assert direct_resultant(n,p,q)==expected,(n,p,q)
    # Exact explicit obstruction to treating the route as pointwise.
    assert hard(25) and factorint((25+1)//2)=={13:1}
    assert hard(841) and factorint((841+1)//2)=={421:1}
    hard_hits={s:w for s,w in hits.items() if hard(s*s)}
    largest=max((p,s,r,e) for s,w in hard_hits.items() for p,r,e in w)
    multi=max((len(w),s,w) for s,w in hits.items())
    print('cyclotomic values',len(rs),'fully factored',factored)
    print('prime candidates',len(pool),'square roots <=',limit,'witness triples',triples,'distinct roots',len(hits),'hard-quarter roots',len(hard_hits))
    print('direct resultant controls',len(controls),'ramified',sum(n%p==0 for n,p,q in controls))
    print('largest hard-quarter prime example (p,s,r,e)',largest)
    print('max simultaneous (count,s,witnesses)',multi)
    print('obstruction examples n=25,841; PASS')


if __name__=='__main__':
    main()
