from math import log, sqrt, cosh, isqrt



def primes_up_to(N):
    flags = bytearray(b'\1') * (N + 1)
    flags[:2] = b'\0\0'
    for p in range(2, isqrt(N) + 1):
        if flags[p]:
            flags[p*p:N+1:p] = b'\0' * ((N-p*p)//p+1)
    return [p for p in range(2, N+1) if flags[p]]


def divisors(n):
    return [d for k in range(1, isqrt(n)+1) if n % k == 0
            for d in ([k] if k*k == n else [k, n//k])]


def second_band(n, primes):
    for p in primes:
        if 2*p > n:
            break
        q, e = p, 1
        while 3*q <= n:
            q *= p
            e += 1
        if 2*q <= n < 3*q:
            yield p, e


def main():
    h = log(1.5)/2
    c = 1/sqrt(6)
    H = 8*(cosh(h/2)-1)
    I, M = sqrt(c)*H, sqrt(3)*h
    B = h*(1+h+log(3))
    print(f'h={h:.12f} H={H:.12f} I={I:.12f} I/h={I/h:.12f} M={M:.12f}')
    # Numerical controls only: proof uses rational inequalities in note.
    for n in (10**14, 10**16, 10**20):
        sing = 1.5*n**0.75*sqrt(log(n)*log(3))
        power = log(4)*sqrt(n/2)
        gap = I - 0.1*h - (2*B+2*H)/sqrt(n) - 2*M*(sing+power+log(6))/n
        assert gap > 0
        print(f'n={n} normalized_margin={gap:.12f}')
    ps = primes_up_to(501**2//2)
    pairs = singular = hard = no_prime = no_odd_power = 0
    for s in range(3,502,2):
        n=s*s
        if not (6*(1 << (n.bit_length()-1)) <= 4*n < 7*(1 << (n.bit_length()-1))):
            continue
        hard += 1
        band = list(second_band(n, ps))
        assert len({p for p,e in band}) == len(band)
        w1 = wo = False
        actual = 0.0
        for p,e in band:
            if p <= 3:
                continue
            pairs += 1
            a = 3*(pow(2,n,p)+1)%p
            v=pow(a,(p-1)//2,p)
            assert v in (0,1,p-1)
            if not v:
                singular += 1
                actual += log(p)
                assert any(pow(2,r,p)==p-1 and (p-1)%(2*r)==0 for r in divisors(n))
            if v == p-1:
                w1 |= e==1
                wo |= e%2==1
        x=n/2
        bound=sum(min(r*log(3),x*log(x)/(2*r)) for r in divisors(n))
        assert actual <= bound+1e-9
        if not w1:
            no_prime += 1
            assert n==25
        if not wo:
            no_odd_power += 1
            assert n==25
    print(f'hard={hard} pairs={pairs} singular={singular} no_prime={no_prime} no_odd_power={no_odd_power}')
    assert list(second_band(25,ps)) == [(3,2),(11,1)]
    assert pow(2,25,11)==10


if __name__ == '__main__':
    main()
