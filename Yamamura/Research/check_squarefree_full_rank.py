"""A full valuation-rank certificate after removing all primes through 60,000.

The 728 conductor columns are in the invertible divisor-product basis.
Band two has ten forced dependencies. Band one repairs these exactly.
"""
from sympy import divisors, factorint, nextprime, primerange

M = 1_336_335
N = M**2
LIMIT = 60_000
D = divisors(N)[1:]
S = list(primerange(LIMIT+1))
SMOOTH = [3, 5, 7, 9, 11, 13, 15, 21, 25, 33]


def negative(x, p):
    symbol = pow(x, (p-1)//2, p)
    assert symbol in (1, p-1)
    return int(symbol == p-1)


def insert(basis, row):
    while row:
        j = row.bit_length()-1
        if j not in basis:
            basis[j] = row
            return
        row ^= basis[j]


def tables():
    out = {}
    for q in S[1:]:
        table = bytearray([1])*q
        for i in range((q+1)//2):
            table[i*i % q] = 0
        out[q] = table
    return out


def check():
    assert len(D) == 728 and len(S) == 6057 and D[:10] == SMOOTH
    # Each relation has its own d coordinate plus the parity support
    # of the integer 3(1+2^d). Column zero is the least significant bit.
    pos = {q: i for i, q in enumerate(S)}
    masks = []
    for d in SMOOTH:
        support = [q for q, e in factorint(3*(1+2**d)).items() if e % 2]
        assert all(q in pos for q in support)
        masks.append(sum(1 << pos[q] for q in support) |
                     (1 << (len(S)+D.index(d))))

    tbl = tables()
    basis = {}
    second = {}
    restricted = {}
    for band, length in [(2, 7200), (1, 32)]:
        p = N//(band+1)
        for i in range(length):
            p = int(nextprime(p))
            assert LIMIT < p < 2**64 and band*p <= N < (band+1)*p
            marks = [int(p % 8 in (3, 5))] + [
                tbl[q][p % q] ^ int(p % 4 == q % 4 == 3) for q in S[1:]
            ]
            if i in (0, length-1):
                assert marks == [negative(q, p) for q in S]
            # The aggregate for d has the character of 3(1+2^d)
            # in Band 2. Band 1 gives square units in every column.
            vals = [negative(3*(1+pow(2, d, p)), p) for d in D] if band == 2 else [0]*len(D)
            row = int(''.join(map(str, (marks+vals)[::-1])), 2)
            restrictions = sum(((row & mask).bit_count() % 2) << j
                               for j, mask in enumerate(masks))
            if band == 2:
                assert restrictions == 0
                insert(second, row >> len(S))
            else:
                insert(restricted, restrictions)
            insert(basis, row)
        print("band, rows, last prime, accumulated rank", band, length, p, len(basis),
              flush=True)
        if band == 2:
            assert len(basis) == len(S)+len(D)-len(masks)
            assert len(second) == len(D)
    assert len(restricted) == len(masks)
    assert len(basis) == len(S)+len(D)
    print("untwisted rank, repaired relations, rank after deletion",
          len(second), len(restricted), len(basis)-len(S))


if __name__ == "__main__":
    check()
