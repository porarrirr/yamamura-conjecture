"""Exact integer certificates for rank and possible small primes at n = 3^2432."""

from math import gcd, isqrt, prod

K = 2432
N = 3**K
J = 9
B = 3**J
LIMIT = 1_000_000


def primes_up_to(bound):
    sieve = bytearray(b"\1") * (bound + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            sieve[p*p::p] = b"\0" * ((bound - p*p) // p + 1)
    return [i for i in range(2, bound + 1) if sieve[i]]


def possibilities(primes):
    # For p != 3 put f = 3^v_3(p-1), u = N/f and p = 1 + a*f.
    # Every prime that matters has 0 < 2*a < u and a*(u+B) < 2*B^2.
    wheel = prod(p for p in primes if p <= 50_000)
    assert 3 ** (K - 2*J) > 50_000
    raw = 0
    kept = []
    for j in range(1, 2*J):
        u = 3**j
        f = N // u
        for a in range(2, min((u+1)//2, (2*B*B-1)//(u+B) + 1), 2):
            if a % 3 == 0:
                continue
            raw += 1
            x = a*f + 1
            if gcd(wheel, x) == 1:
                kept.append(x)
    assert len(set(kept)) == len(kept)
    print("candidates before / after small prime division", raw, len(kept))
    return kept


def band_primes(primes, j):
    for p in primes:
        if p < 5:
            continue
        # The largest e with p^e <= N. The bit length is only an initial guess.
        e = K * 3 // (2 * p.bit_length())
        v = p**e
        while v > N:
            v //= p
            e -= 1
        while v * p <= N:
            v *= p
            e += 1
        assert e >= 1 and v <= N < v * p
        if j*v <= N < (j+1)*v:
            yield p, e


def auxiliary_signs(p):
    # V_{3^i} mod squares is 3*(1 + 2^(3^i)) on a second-band row.
    x = 2
    for _ in range(K):
        x = x*x*x % p
        yield pow(3*(1+x), p//2, p)


def certify(primes, j, candidates):
    width = len(candidates) if j == 1 else K
    pivots = {}
    skipped = used = 0
    for p, e in band_primes(primes, j):
        values = (pow(x, p//2, p) for x in candidates) if j == 1 else auxiliary_signs(p)
        row = 0
        for v in values:
            if v == 0:
                skipped += 1
                break
            assert v in (1, p-1)
            row = (row << 1) | int(v == p-1)
        else:
            used += 1
            while row:
                k = row.bit_length() - 1
                if k not in pivots:
                    pivots[k] = row
                    break
                row ^= pivots[k]
            if len(pivots) == width:
                print("band, rank, rows, discarded, last p, last e", j, width, used, skipped, p, e)
                return
    raise AssertionError((j, len(pivots), width))


def check_small():
    # Use determinants of multiplication modulo X^(2*d/3)+X^(d/3)+1.
    # A_n is cleared by lcm(1,...,n). This check is independent of the
    # character tests and uses no factorization of the resulting norms.
    from math import lcm
    checked = 0
    support = 0
    for k in range(1, 7):
        n = 3**k
        L = lcm(*range(1, n+1))
        for i in range(1, min(4, k)+1):
            d = 3**i
            h = d//3
            coeff = [0]*d
            coeff[0] = L
            for j in range(1, n+1):
                coeff[j % d] += L//j
            mat = [[coeff[(j-r) % d] - coeff[(j % h+2*h-r) % d]
                    for r in range(2*h)] for j in range(2*h)]
            # Bareiss elimination. No row swaps are needed in these cases.
            prev = 1
            for j in range(2*h-1):
                pivot = mat[j][j]
                assert pivot
                for r in range(j+1, 2*h):
                    for s in range(j+1, 2*h):
                        v = pivot*mat[r][s] - mat[r][j]*mat[j][s]
                        mat[r][s], remainder = divmod(v, prev)
                        assert remainder == 0
                prev = pivot
            R = mat[-1][-1]
            assert R > 0
            checked += 1
            B0 = n//d
            for p in primes_up_to(n):
                v, x = 0, R
                while x % p == 0:
                    x //= p
                    v += 1
                if v % 2:
                    f = gcd(p-1, n)
                    u = n//f
                    a = (p-1)//f
                    assert f >= 3 and a % 2 == 0 and a % 3
                    assert 2*a < u and a*(u+B0) < 2*B0**2 and B0 > 3
                    support += 1
                pe = p
                while pe*p <= n:
                    pe *= p
                if p >= 5 and n < 2*pe:
                    assert pow(R, p//2, p) == 1
                if p >= 5 and 2*pe <= n < 3*pe:
                    # Phi_d(-2) = (2^d+1)/(2^(d/3)+1).
                    assert pow(R, p//2, p) == pow((2**d+1)//(2**h+1), p//2, p)
    print("small exact resultants, odd valuations through the degree", checked, support)


def main():
    check_small()
    h = N.bit_length()-3
    assert 6 << h <= N < 7 << h
    print("bits, dyadic index, top columns", N.bit_length(), h, J+1)
    primes = primes_up_to(LIMIT)
    candidates = possibilities(primes)
    certify(primes, 1, candidates)
    certify(primes, 2, candidates)


if __name__ == "__main__":
    main()
