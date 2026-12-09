"""Exact controls for normalized harmonic prefix and singular row transfer.
No huge integer norms are constructed. Split local norms use all Hensel roots.
"""
from math import gcd, isqrt, lcm


def prime(t):
    return t > 1 and all(t % d for d in range(2, isqrt(t) + 1))


def exponent(n, p):
    e, b = 0, 1
    while b*p <= n:
        e, b = e+1, b*p
    return e


def prefix(n, p, M):
    e = exponent(n, p)
    assert e >= M
    return tuple(n//p**(e-j) for j in range(M))


def hard(n):
    k = n.bit_length()-1
    return 6*2**k <= 4*n < 7*2**k


def normalized_value(n, p, M, z):
    e, mod = exponent(n,p), p**M
    assert e >= M
    return sum(p**j * pow(z, i*p**(e-j), mod) * pow(i,-1,mod)
               for j in range(M) for i in range(1,n//p**(e-j)+1)
               if i%p) % mod


def direct_value(n, p, M, z):
    e, mod = exponent(n,p), p**M
    v = p**e % mod
    for k in range(1,n+1):
        a, j = k, 0
        while a%p == 0:
            a//=p
            j+=1
        if e-j < M:
            v += p**(e-j)*pow(z,k,mod)*pow(a,-1,mod)
    return v % mod


def split_norm(n, p, M, d):
    mod = p**M
    roots = [z for z in range(1,mod) if pow(z,d,mod)==1 and
             all(pow(z,i,mod)!=1 for i in range(1,d) if d%i==0)]
    assert len(roots)==sum(gcd(i,d)==1 for i in range(1,d+1))
    values = [normalized_value(n,p,M,z) for z in roots]
    result = 1
    for v in values:
        result=result*v%mod
    return roots, values, result


def main():
    checks=0
    for p in (3,5,7,11):
        for n in (p**2+1,2*p**2+3,p**3+2):
            for z in range(p):
                assert normalized_value(n,p,2,z)==direct_value(n,p,2,z)
                checks+=1
    N,t,p = 403225,48731,11
    NN=N*t*t
    assert N==635**2 and NN== (635*t)**2
    assert prime(t) and gcd(N,t)==1 and t%lcm(p,p-1,2)==1
    assert hard(N) and hard(NN)
    assert prefix(N,p,2)==prefix(NN,p,2)==(2,27)
    roots, values, R=split_norm(N,p,2,5)
    assert roots==[3,9,27,81] and values==[46,11,111,12] and R==22
    assert (roots,values,R)==split_norm(NN,p,2,5)
    assert values==[direct_value(N,p,2,z) for z in roots]
    assert pow(-2,5,p)==1 and (-2)%p!=1
    # h_2 has only one nonzero root of order 5; all other old factors are units.
    assert [x for x in range(1,p) if (x+x*x*pow(2,-1,p))%p==0]==[9]
    assert exponent(N,p)==5 and exponent(NN,p)==14
    # New individual conductors d*t^a: t fixes every root of h_2,
    # t is 1 mod p and p-1, so the polynomial quotient gives residue 1.
    assert t%p==t%(p-1)==t%5==1
    N2=911055**2
    assert hard(N2) and gcd(N2,11*19)==1
    for p,d,pr,expected in [(11,5,(2,32),33),(19,9,(2,48),38)]:
        assert prefix(N2,p,2)==pr and N2%d==0
        assert [x for x in range(1,p) if (x+x*x*pow(2,-1,p))%p==0]==[p-2]
        assert pow(p-2,d,p)==1 and all(pow(p-2,i,p)!=1 for i in range(1,d) if d%i==0)
        _,_,R=split_norm(N2,p,2,d)
        assert R==expected and R%p==0 and R%(p*p)!=0
    print(f'PASS: {checks} direct/prefix evaluations, four direct seed-root evaluations, '
          'two equal split norms, two simultaneous singular seed norms; '
          f'N={N}, t={t}, Nnew={NN}, normalized norm mod 121=22')


if __name__=='__main__':
    main()
