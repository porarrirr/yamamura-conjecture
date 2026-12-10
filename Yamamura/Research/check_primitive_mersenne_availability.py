#!/usr/bin/env python3
"""Pure-integer checks of the mod-12 dichotomy, with a sharpness control."""
def factors(n):
    f = {}
    q = 2
    while q*q <= n:
        while n % q == 0:
            f[q] = f.get(q,0)+1
            n //= q
        q += 1
    if n > 1:
        f[n] = 1
    return f


def order(p):
    assert factors(p) == {p: 1} and p > 2
    x = 1
    for j in range(1,p):
        x = (2*x) % p
        if x == 1:
            return j
    raise AssertionError(p)


def eval_odd_cyclotomic(limit):
    values = {}
    for d in range(1,limit+1,2):
        y = (1 << d)-1
        for a,v in values.items():
            if d % a == 0:
                y,r = divmod(y,v)
                assert r == 0
        values[d] = y
    return values


def main():
    C = eval_odd_cyclotomic(1001)
    for d,v in C.items():
        sf = all(j == 1 for j in factors(d).values())
        assert v % 12 == (7 if d > 1 and sf else 1)
    # Every nontrivial squarefree divisor of 105 except 21 has a
    # negative-class prime of exactly that order; at 21 there is none.
    rows = {3:7, 5:31, 7:127, 15:151, 35:122921, 105:29191}
    assert all(105 % d == 0 and C[d] % p == 0 and p % 12 in (5,7)
               and order(p) == d for d,p in rows.items())
    assert C[21] == 7*337 and order(7) == 3 and order(337) == 21
    assert 7 % 12 == 7 and 337 % 12 == 1
    assert {p for p in (5,7) if p % 12 in (5,7) and
            105 % (p*order(p)) == 0} == {7}
    print(f"{len(C)} exact cyclotomic residues; six exact-order primes for s=105; d=21 sharpness control PASS")


if __name__ == "__main__":
    main()
