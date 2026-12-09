from math import gcd, lcm
from sympy import isprime, jacobi_symbol, legendre_symbol, primerange


def phi(q, a):
    d = q**a
    return ((1 << d) + 1) // ((1 << (d//q)) + 1)


def hard(n):
    Q = 1 << (n.bit_length()-1)
    return 3*Q <= 2*n and 4*n < 7*Q


def main():
    count = 0
    for q in primerange(5, 102):
        for a in (2, 3) if q <= 19 else (2,):
            d = q**a
            P = phi(q, a)
            assert P % 8 == 1 and P % q != 0
            for k in range(3, q+2):
                if (q+1) % lcm(k, 2):
                    continue
                A = 3*((1 << k)-(-1)**k)
                assert gcd(A, P) == 1
                assert jacobi_symbol(A, P) == -1
                for sign in (1, -1):
                    n = sign*k % d
                    if n % 2 == 0:
                        n += d
                    assert jacobi_symbol(3*((1 << n)+1), P) == -1
                    count += 1
    witnesses = [
        (11,6,2,117371,2,-1,166041),
        (17,18,2,72251,2,-1,113649),
        (29,5,2,114377,2,1,162701),
        (29,5,2,114377,2,-1,163225),
        (29,6,2,114377,2,1,161783),
        (29,6,2,114377,2,-1,162449),
        (47,8,2,618521,1,1,1255),
    ]
    for q,k,a,p,e,sign,s in witnesses:
        d=q**a; n=s*s
        assert isprime(q) and isprime(p) and (q+1)%lcm(k,2)==0
        assert pow(2,d,p)==p-1 and pow(2,d//q,p)!=p-1
        assert s%2 and s%p and (n-sign*k)%d==0
        assert 2*p**e<=n<3*p**e and hard(n)
        assert legendre_symbol(3*(pow(2,n,p)+1),p)==-1
    # Pointwise obstruction: even allowing k=3,4, and both signs.
    n=841; compatible=[]; primes=[]
    assert hard(n)
    for q in primerange(5, 16):
        d=q*q
        while 4*d+2<=n:
            for k in range(3,q+2):
                if (q+1)%lcm(k,2)==0 and ((n-k)%d==0 or (n+k)%d==0):
                    compatible.append((q,d,k))
                    for p in range(2*d+1,n//2+1,2*d):
                        if isprime(p):
                            primes.append(p)
                            assert not (pow(2,d,p)==p-1 and pow(2,d//q,p)!=p-1)
            d*=q
    assert compatible==[(7,49,8),(11,121,6)] and primes==[197]
    print(f'PASS: {count} signed Jacobi identities, {len(witnesses)} hard-quarter witnesses, n=841 obstruction')

if __name__=='__main__':
    main()
