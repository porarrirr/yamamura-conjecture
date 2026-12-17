"""Certify a common progression by exact second-band character matrices.

The modulus M is the lcm of p-1 for the accepted rows. No probabilistic
primality test or floating-point comparison enters the certificate.
"""

from math import gcd, isqrt, lcm
from hashlib import sha256

Y = 5 << 2046
U, A, B = 1001, 3, 1009
POOL = lcm(*range(1, 641))
LIMIT = 650_000


def require(ok, *info):
    if not ok:
        raise ValueError(info)


def prime_table(limit):
    prime = bytearray(b'\x01') * (limit + 1)
    prime[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes(1 + (limit - p*p) // p)
    return prime


def example(prime):
    # CRT for q = 1 mod R, q = B mod POOL, then a fixed offset.
    r = 647
    R = r**110
    step = POOL * R
    first = 1 + R * ((B - 1) * pow(R, -1, POOL) % POOL)
    first += ((Y - first + step - 1) // step) * step
    q = first + 93 * step
    require(Y <= q and 100*q <= 101*Y and q % POOL == B)
    # Every prime divisor s of q has R | ord_s(2) | s-1, hence s > sqrt(q).
    require(prime[r] and (q-1) % R == 0 and R*R > q)
    require(pow(2, q-1, q) == 1 and gcd(pow(2, (q-1)//r, q) - 1, q) == 1)
    return q


def common_bands(prime):
    bands = {(u,j): [] for j in range(1, A+1) for u in range(1, U+1, 2)}
    bounds = [(j, Y**(2*j), (101*Y)**(2*j), 3*100**(2*j))
              for j in range(1, A+1)]
    for p in range(max(5, U+1), LIMIT+1):
        if not prime[p] or (p-1) % B == 0 or POOL % (p-1):
            continue
        log_bound = (p**128).bit_length()
        for j, low, high, scale in bounds:
            # p^e < 2^(log_bound * e / 128) <= low/4 at the starting exponent.
            e = 128 * (low.bit_length()-3) // log_bound
            power = p**e
            while 2*power <= U*U*low:
                umin = isqrt((2*power - 1) // low) + 1
                umax = isqrt((scale*power - 1) // high)
                for u in range(umin | 1, min(U, umax)+1, 2):
                    bands[u,j].append((p,e))
                e, power = e+1, power*p
    return bands


def lengths(u, j):
    lower = [d for d in range(1, u) if (u*u) % d == 0]
    divisors = lower + [u] + [u*u//d for d in reversed(lower)]
    return [d * B**i for d in divisors for i in range(2*j+1) if d > 1 or i > 0]


def row(p, ts):
    bits = 0
    for t in ts:
        z = 3 * (pow(2, t % (p-1), p) + 1) % p
        if z == 0:
            return None
        symbol = pow(z, (p-1)//2, p)
        require(symbol in (1, p-1), p, t)
        bits = (bits << 1) | int(symbol == p-1)
    return bits


def basis(u, j, rows, used, digest):
    ts = lengths(u, j)
    pivots = {}
    low, high = u*u*Y**(2*j), u*u*(101*Y)**(2*j)
    for p,e in sorted(rows, key=lambda pair: pair[0] not in used):
        bits = row(p, ts)
        if bits is None:
            continue
        w = bits
        while w and w.bit_length() in pivots:
            w ^= pivots[w.bit_length()]
        if w:
            require(e >= 1 and 2*p**e <= low and high < 3*100**(2*j)*p**e)
            pivots[w.bit_length()] = w
            used.add(p)
            digest.update(f"{u} {j} {p} {e} {bits}\n".encode())
            if len(pivots) == len(ts):
                return len(ts)
    raise ValueError((u, j, len(pivots), len(ts), len(rows)))


def main():
    prime = prime_table(LIMIT)
    require(prime[B] and B > U and Y > LIMIT)
    q = example(prime)
    bands = common_bands(prime)
    digest = sha256()
    used = set()
    ranks, quarter = {}, []
    for u,j in bands:
        ranks[u,j] = basis(u, j, bands[u,j], used, digest)
        n = (u*q**j)**2
        h = 1 << (n.bit_length()-1)
        if 6*h <= 4*n < 7*h:
            quarter.append((u,j))
    modulus = lcm(*(p-1 for p in used))
    require(POOL % modulus == 0 and (q-B) % modulus == 0)
    require(modulus == POOL and modulus**2 < Y and (1,1) in quarter)
    print('U, A, B:', U, A, B)
    print('matrices, total rank:', len(ranks), sum(ranks.values()))
    print('maximum rank, (u,j):', max((rank,k) for k,rank in ranks.items()))
    print('distinct row primes, min, max:', len(used), min(used), max(used))
    print('bits of M, POOL, q:', modulus.bit_length(), POOL.bit_length(), q.bit_length())
    print('third-quarter examples:', len(quarter), quarter[:5])
    print('selected rows SHA-256:', digest.hexdigest())


if __name__ == "__main__":
    main()
