"""Exact exclusion for all odd prime-power degrees at gaps 20, 22, 24."""
from check_prime_square_gap import (X, sp, gcd, reflection, candidates,
                                    pgcd, sub1, power)


def candidate_resultant(g, c):
    P = sp.Poly.from_list(c[::-1], X)
    Q = sp.Poly.from_dict({(j*g,):v for j,v in enumerate(c)}, X)
    den, U = Q.to_field().rem(P.to_field()).clear_denoms(convert=True)
    # Denominator clearing must lose no primes p>g.
    d = int(den)
    for k in range(2,g+1):
        while (v:=gcd(d,k)) > 1:
            d //= v
    assert d == 1
    R = abs(int(P.resultant(U)))
    assert R > 0
    # Every possible p is strictly larger than g.
    for k in range(2,g+1):
        while (v:=gcd(R,k)) > 1:
            R //= v
    return R


def main():
    expected = {20:(11374,[(251,1,271)]),
                22:(13664,[(19,1,41)]),
                24:(18925,[(127,1,151)])}
    for g in expected:
        c = reflection(g)
        R = candidate_resultant(g,c)
        out=[];tested=0
        for q in candidates(g):
            n=q; a=1
            while n+g <= R:
                p=n+g; tested+=1
                if R%p==0:
                    # These particular survivors are small; certify primality
                    # by exact trial division, rather than probabilistic tests.
                    from math import isqrt
                    assert p<1000 and all(p%k for k in range(2,isqrt(p)+1))
                    D=pgcd(c,sub1(power([0,1],n,c,p),p),p)
                    assert D in ([1],[p-1,1]),(g,q,a,p,D)
                    out.append((q,a,p))
                n*=q; a+=1
        assert (R.bit_length(),out)==expected[g]
        print('gap',g,'resultant bits',R.bit_length(),'tested powers',tested,
              'divisors',out,flush=True)
    print('PASS all odd prime-power exponents at gaps 20,22,24',flush=True)

if __name__=='__main__':
    main()
