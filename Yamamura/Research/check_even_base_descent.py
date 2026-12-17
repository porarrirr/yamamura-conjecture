"""A deterministic finite check of the near-top construction with CPython 3.12."""

from math import isqrt, lcm, log, prod


def require(test, *args):
    if not test:
        raise ValueError(args)


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def bank(k, modulus):
    # The float calculation only proposes an exponent. Integer inequalities
    # check the entire band [1.60,1.61] * 2^k for every retained prime.
    for p in range(50_015, 6_000_000, 24):
        if modulus % (p-1) or not prime(p):
            continue
        e = int((k*log(2)-log(1.32))/log(p))
        if (k*log(2)-log(1.32)) - e*log(p) >= 0.30:
            continue
        require(p % 24 == 23 and e > 0, p, e)
        require(200*p**e <= 160 << k and 161 << k < 300*p**e, p, e)
        yield p, e


def main():
    k = 131_072
    modulus = 2*lcm(*range(1, 450, 2))
    labels = [457**2] + [p for p in range(451, 2000) if prime(p)][:95]
    require(len(set(labels)) == 96, labels)
    require(prime(457), 457)
    tprod = prod(labels[1:])
    d = tprod * ((457*pow(tprod, -1, modulus)) % modulus)
    lower = isqrt((8 << k)//5) + 1
    z = (lower+d-1)//d
    w = z + (1-z) % modulus
    m = d*w
    n = m*m
    require(m % 2 == 1 and m % modulus == 457, m.bit_length())
    require(160 << k <= 100*n < 161 << k, n.bit_length())
    lengths = [n] + [q*w*w for q in labels[1:]]
    require(len(set(lengths)) == 96, "distinct lengths")
    for s, t in zip(lengths, labels, strict=True):
        require(n % s == 0 and s % 2 == 1 and s % modulus == t, t)
    basis, rows = {}, list(bank(k, modulus))
    detected = 0
    for p, e in rows:
        require(pow(2, p//2, p) == pow(3, p//2, p) == 1, p)
        row = 0
        for i, (s, t) in enumerate(zip(lengths, labels, strict=True)):
            # Unit square factors in the monic resultant can be omitted.
            u = (1+pow(2, s % (p-1), p))*pow(3, -1, p) % p
            v = pow(u, p//2, p)
            require(v in (1, p-1) and v == pow(3*(2**t+1), p//2, p), p, t)
            row |= (v == p-1) << i
        detected += row & 1
        while row:
            j = row.bit_length()-1
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
    require(len(basis) == len(labels), "rank", len(basis))
    print(f"degree_bits={n.bit_length()} shortest_bits={min(lengths).bit_length()}")
    print(f"modulus_bits={modulus.bit_length()} labels={len(labels)} last={labels[-1]}")
    print(f"rows={len(rows)} first={rows[0]} last={rows[-1]} rank={len(basis)} {detected=}")


if __name__ == "__main__":
    main()
