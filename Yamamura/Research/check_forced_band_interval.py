"""Construct and independently verify the complete dyadic-window certificate."""
import argparse
from math import isqrt, log2, prod
from pathlib import Path

K = 6525
A, H = 6 << (K-2), 7 << (K-2)
START = [
    (2, [257]), (3, [7]), (3, [109]), (7, [29, 5419]),
    (11, [3169, 30493]), (13, [79, 313, 224771]),
    (23, [178481, 217351]), (17, [409, 9283, 394129]),
    (5, [11, 673201]), (5, [340801, 1051]), (19, [419, 41801, 217361]),
]


def primes_to(n):
    tab = bytearray(b"\1")*(n+1)
    tab[:2] = b"\0\0"
    for p in range(2, isqrt(n)+1):
        if tab[p]:
            tab[p*p::p] = bytes((n-p*p)//p+1)
    return [i for i in range(n+1) if tab[i]]


def divisors(n):
    out = [1]
    for p in primes_to(23):
        before, t = len(out), 1
        while n%p == 0:
            n //= p
            t *= p
            out.extend(a*t for a in out[:before])
    assert n == 1
    return sorted(d for d in out if d%2 == 0 and d < 10**6)


def generate():
    # The search uses logs, Fermat screening and Euler's criterion. Its output
    # is untrusted. The checker below does not depend on this search.
    steps = START.copy()
    u = 8*prod(r for r, _ in steps)
    ds = divisors(u)
    trial = primes_to(100000)
    for r in primes_to(7000):
        if u%r == 0:
            continue
        inv = pow(u, -1, r)
        missing = [(a*a-1)*inv%r for a in range(r//2+1) if a != 1]
        chosen = []
        for d in ds:
            p = 1+r*d
            e = int((K+log2(.75))/log2(p))
            if (K+log2(.75))%log2(p) > .37 or not (2*p**e <= A and H <= 3*p**e):
                continue
            if pow(2, p-1, p) != 1:
                continue
            if any(p%q == 0 for q in trial if q*q <= p):
                continue
            z = pow(2, u%(p-1), p)
            if z == 1:
                continue
            left = [j for j in missing if pow(3*(1+2*pow(z, j, p)), p//2, p) != p-1]
            if len(left) < len(missing):
                chosen.append(p)
            missing = left
            if not missing:
                break
        if missing:
            continue
        steps.append((r, chosen))
        u *= r
        if u >= H:
            return steps
        if len(ds) < 60000:
            ds = sorted(ds+[d*r for d in ds if d*r < 10**6])
    raise AssertionError("insufficient modulus")


def require(ok, *data):
    if not ok:
        raise ValueError(data)


def check_prime(p):
    # Trial division by every odd integer. No probable-prime test.
    require(p >= 5 and p%2 == 1, p)
    for i in range(3, isqrt(p)+1, 2):
        require(p%i != 0, p, i)


def check_band(p):
    # Largest e with p^e <= A/2, by integer comparisons only.
    low, high = 0, A.bit_length()//(p.bit_length()-1)+1
    while high-low > 1:
        mid = (low+high)//2
        if 2*p**mid <= A:
            low = mid
        else:
            high = mid
    require(low > 0 and 2*p**low <= A and H <= 3*p**low, p, low)


def jacobi(a, p):
    a %= p
    sign = 1
    while a:
        while a%2 == 0:
            a //= 2
            if p%8 in (3, 5):
                sign = -sign
        if a%4 == p%4 == 3:
            sign = -sign
        a, p = p%a, a
    return sign if p == 1 else 0


def verify(steps):
    u, digits, rows = 8, 0, []
    for r, ps in steps:
        require(r >= 2 and ps, r)
        # Valid for composite r as well. Include a = 0.
        squares = {a*a%r for a in range(r)}
        live = [j for j in range(1, r) if (1+u*j)%r in squares]
        digits += len(live)
        for p in ps:
            check_prime(p)
            check_band(p)
            z = pow(2, u, p)
            require(pow(z, r, p) == 1, r, p)
            live = [j for j in live if jacobi(3*(1+2*pow(z, j, p)), p) != -1]
            rows.append(p)
        require(not live, r, live[:5])
        u *= r
    require(H <= u, u.bit_length())
    first, last = isqrt(A-1)+1, isqrt(H-1)
    count = (last+1)//2-first//2
    print("steps", len(steps), "digits", digits, "rows", len(rows),
          "distinct", len(set(rows)), "max prime", max(rows))
    print("final bits", u.bit_length(), "floor(U/H)", u//H,
          "odd roots", str(count)[:16], "followed by", len(str(count))-16, "more digits")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--read", type=Path)
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    if args.read:
        data = [list(map(int, line.split())) for line in args.read.read_text().splitlines()]
        steps = [(row[0], row[1:]) for row in data]
    else:
        steps = generate()
    verify(steps)
    if args.write:
        args.write.write_text("".join(" ".join(map(str, [r, *ps]))+"\n" for r, ps in steps))


if __name__ == "__main__":
    main()
