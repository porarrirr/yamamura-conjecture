"""Exact second-band signs in one interval of odd roots. Run under Python 3.12."""
from bisect import bisect_right
from math import gcd, isqrt, lcm


A = 1630329234978434498413587446595005458612161473945742747197845945249353289773235585544329844490158446523610405273600001
B = 1631092245974019220187098672079951844305813907236647088955068265291636843471644861729594326385176196881561664303923201
C = 1630827674276219300961696001544178479588940921804441490703991649698797521951007472400866593315358859025603000914037249
E = 1630668025199035415817403432242160353959837778811244396380942981655004672412318750726786071166567649895479025283420801
CAP = 12763


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


def is_prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def order(p):
    x = 1
    for d in range(1, p):
        x = 2 * x % p
        if x == 1:
            return d
    raise ArithmeticError(p)


def sign(p, m):
    # Euler's criterion, with 0 distinct from both signs.
    return pow(3 * (1 + pow(2, m * m, p)), p // 2, p)


def common_band():
    check(3 << 777 <= A*A < B*B < 7 << 776, "interval")
    check(A % 2 == B % 2 == 1, "parity")
    check(A < 2**390 and (A-1) % 2**195 == 0 and pow(41, (A-1)//2, A) == A-1, "Proth")
    check(1 < 7247 < B and B % 7247 == 0, "factor")
    rows = {}
    count = 0
    for p in range(5, CAP+1):
        if not is_prime(p):
            continue
        count += 1
        y, e = p, 1
        while 2*y <= B*B:
            if 3*y > A*A:
                check(2*y < A*A and B*B < 3*y, ("partial band", p, e))
                rows[p] = e
            y *= p
            e += 1
    for m, least in ((A, 12743), (B, 12763)):
        # A direct square table for each prime checks the endpoint signs.
        hits = []
        for p in rows:
            z = 3 * (1 + pow(2, m*m, p)) % p
            check(z != 0, (p, m))
            if all(i*i % p != z for i in range(p)):
                hits.append(p)
        check(hits[0] == least, hits)
        print("endpoint", "A" if m == A else "B", hits)
    print(f"primes={count} active={len(rows)}")
    check(count == 1521 and len(rows) == 72, count)
    return rows


def offsets(periods):
    D = lcm(2, *periods.values())
    use = {}
    for p, d in periods.items():
        t = lcm(2, *(v for q, v in periods.items() if q != p))
        for i in range(D // t):
            x = 1 + t*i
            if gcd(x, D) == 1 and sign(p, x) == p - 1:
                use[p] = t*i
                break
    check(len(use) == 35, use)
    # F is the largest divisor of D supported on primes coprime to
    # all of the indices D/t. Remove their prime factors to full depth.
    F = D
    for p in use:
        t = lcm(2, *(v for q, v in periods.items() if q != p))
        while gcd(F, D // t) != 1:
            F //= gcd(F, D // t)
    N = D // F
    check(gcd(N, F) == 1 and N % 2 == 0, "coprimality")
    for p, u in use.items():
        check(u % F == 0 and u % 2 == 0 and gcd(1+u, D) == 1, p)
        check(all(u % d == 0 for q, d in periods.items() if q != p), p)
        check(sign(p, 1+u) == p-1, p)
    print(f"switches={len(use)}", *use)
    print(f"{D=} {F=}")
    return use, N, F


def check_large_examples(D):
    # Every prime dividing C must be 1 modulo G, by the order of 3.
    G = gcd(C-1, D)
    check(G*G > C and pow(3, C-1, C) == 1, G)
    rest = G
    for q in range(2, CAP+1):
        if rest % q:
            continue
        check(is_prime(q) and gcd(C, pow(3, (C-1)//q, C)-1) == 1, q)
        while rest % q == 0:
            rest //= q
    check(rest == 1, rest)
    check(E % 113 == 0 and 113 < E, E)
    for label, m, goal in (("C", C, 17957), ("E", E, 15077)):
        check(A < m < B and m*m % D == 1, m)
        n = m*m
        for p in range(5, goal+1):
            if not is_prime(p):
                continue
            y, e = p, 1
            while 2*y*p <= n:
                y *= p
                e += 1
            if not 2*y <= n < 3*y:
                continue
            z = 3 * (1 + pow(2, n, p)) % p
            if all(i*i % p != z for i in range(p)):
                check(p == goal, (label, p))
                print(f"{label} least={p} exponent={e} residue={z}")
                break
        else:
            raise ArithmeticError(label)


def translations(N, F):
    # Enumerate choices of 1 or -1 modulo the full prime powers of F.
    ks = [0]
    rest = F
    for p in range(2, CAP+1):
        if rest % p:
            continue
        v = 1
        while rest % p == 0:
            rest //= p
            v *= p
        delta = (-2 * pow(N * (F//v), -1, v) % v) * (F//v)
        ks += [(k + delta) % F for k in ks]
    check(rest == 1 and len(ks) == len(set(ks)) == 16384, len(ks))
    check(all(k * (N*k + 2) % F == 0 for k in ks), "invalid shift")
    ks.sort()
    cycle = ks + [k+F for k in ks]
    width = (B-A)//N
    check(0 < width < F, width)
    # For each starting point in the cycle count successors up to width.
    least = min(bisect_right(cycle, x+width)-i-1 for i, x in enumerate(ks))
    check(least == 11, least)
    print(f"translations={len(ks)} min_roots={least}")
    # Count the independent square roots of 1 modulo N.
    rest = N
    powers = []
    for q in range(2, CAP+1):
        if rest % q:
            continue
        v = 1
        while rest % q == 0:
            rest //= q
            v *= q
        powers.append(v)
    check(rest == 1 and len(powers) == 35 and powers[0] == 128, powers)
    count = 1
    for v in powers:
        count *= sum(j*j % v == 1 for j in range(v))
    check(count == 2**36, count)
    print(f"lower bound for each pattern = {least * count}")
    return ks


def main():
    periods = {p: order(p) for p in common_band()}
    use, N, F = offsets(periods)
    ks = translations(N, F)
    D = N*F
    check_large_examples(D)
    # Check the empty pattern, each singleton and the full pattern
    # at actual roots. The count for all patterns follows from the cyclic gaps.
    for S in [(), *((p,) for p in use), tuple(use)]:
        x = 1 + sum(use[p] for p in S)
        roots = [A + (x+N*k-A) % D for k in ks]
        roots = [m for m in roots if m <= B]
        check(len(roots) >= 11, S)
        for m in roots:
            check(gcd(m, D) == 1, m)
            for p in periods:
                check(sign(p, m) == (p-1 if p in S else 1), (p, m))
        if not S:
            print(f"all-positive roots={len(roots)} first={min(roots)}")


if __name__ == "__main__":
    main()
