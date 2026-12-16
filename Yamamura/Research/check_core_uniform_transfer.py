"""Pointwise test of the two families of rows in core-uniform-transfer.md."""

from math import gcd, isqrt


def prime(n):
    return n > 2 and n % 2 == 1 and all(n % d for d in range(3, isqrt(n) + 1, 2))


def bit(x, p):
    z = pow(x, (p - 1) // 2, p)
    assert z in (1, p - 1)
    return int(z == p - 1)


def row(p, q):
    # Divisor order (3,9,q,3q,9q,q²,3q²,9q²).
    raw = {(i,j): bit(1 - pow(-2, 3**i * q**j, p), p)
           for j in range(3) for i in range(3)}
    def entry(i, j):
        return (raw[i,j] ^ raw.get((i-1,j), 0) ^ raw.get((i,j-1), 0)
                ^ raw.get((i-1,j-1), 0))
    return sum(entry(i,j) << (3*j+i-1) for i,j in raw if i+j)


def main():
    # Dropping the multiplier congruence can genuinely cancel one old row.
    q0 = 9686363
    n0 = 9*q0*q0
    base0 = 1 << (n0.bit_length()-1)
    assert prime(q0) and 6*base0 < 4*n0 < 7*base0
    assert 2*11**14 <= n0 < 3*11**14 and q0 % 10 == 3
    assert row(11, q0) == 250 and bit(3*(1+pow(2, n0, 11)), 11) == 0
    print("canceled row", n0, row(11, q0))
    q = 920741
    n = 9*q*q
    base = 1 << (n.bit_length()-1)
    assert prime(q) and 6*base < 4*n < 7*base
    old = [5, 11]
    fresh = [2*r+1 for r in (1271645992583, 1271645994323, 1271645995439,
                              1271645999999, 1271646004883, 1271646009563)]
    # Interpolation prime. Each prime divisor r of s has 3^210 | (r-1)
    # by the two order checks, and hence r > sqrt(s).
    s = int("1622401334324013769123317932357466668474503779328341119685328111444703414549934518469"
            "8964459539789997773221413621548268512149755570580737572722198179011689907806609103308490503")
    assert s % 8 == 7 and (s-1) % 3**210 == 0 and 3**420 > s
    assert pow(2, s-1, s) == 1 and gcd(pow(2, (s-1)//3, s)-1, s) == 1

    rows = []
    for p in old+fresh:
        assert prime(p)
        power = p
        while power*p <= n:
            power *= p
        assert 2*power <= n < 3*power
        v = row(p, q)
        assert v.bit_count() % 2 == bit(3*(1+pow(2, n, p)), p)
        if p in old:
            assert (q-1) % (p-1) == 0 and v < 4
        else:
            assert (q-s**6) % (p-1) == 0
            # Evaluate the product of six consecutive cyclotomic layers
            # by telescoping Phi_b((-2)^(s^k)) at the endpoints.
            for j in (1, 2):
                for i in (0, 1, 2):
                    u = 1
                    for k in (6*(j-1), 6*j):
                        x = pow(-2, s**k, p)
                        u *= x-1 if i == 0 else 1+pow(x, 3**(i-1), p)+pow(x, 2*3**(i-1), p)
                    assert bit(u, p) == (v >> (3*j+i-1)) & 1
        rows.append(v)
    assert rows[:2] == [3, 2]
    hits = [sum((v & mask).bit_count() % 2 for v in rows)
            for mask in range(1, 256)]
    assert min(hits) > 0
    print("degree", n, "rows", rows, "nonempty products", len(hits), "full hits", hits[-1])


if __name__ == "__main__":
    main()
