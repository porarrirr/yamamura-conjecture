"""Construct and independently verify complete dyadic-window certificates."""
import argparse
from math import isqrt, log2, prod
from pathlib import Path

STARTS = {
    328: [
        (7, [113]), (3, [337]), (23, [30269, 139, 298817]), (3, [3313]),
        (31, [49477, 1437409]), (11, [67, 85009, 630169]), (17, [84457, 1445137]),
        (73, [19273, 30223, 49057, 297841, 627947]), (11, [8713, 49369, 300323]),
    ],
    402: [
        (3, [7]), (5, [31, 11]), (7, [43, 211]), (23, [178481, 5981]), (11, [89, 10627]),
        (31, [373, 29761, 29947]), (17, [3571, 44269, 1094801]), (2, [29921]),
        (5, [1051, 178501]), (7, [108193, 309877, 2290751, 12832513]), (3, [883, 29989]),
        (3, [4591, 12852001]),
    ],
    863: [
        (3, [241]), (5, [41]), (3, [19, 181]), (3, [541]), (11, [8581]), (17, [103, 98227]),
        (2, [29921]), (3, [1514701]), (5, [1601, 79201, 3088801]),
        (19, [229, 419, 15391, 3091111]), (7, [281, 35911]),
        (13, [7489, 35803, 2144143, 129329201]), (3, [129506851, 236293201]),
        (5, [52501, 2142001, 73359001]),
    ],
    2196: [
        (3, [7]), (7, [5419]), (3, [1009]), (5, [71, 29191]), (2, [4481]), (11, [89, 8581]),
        (23, [5981, 16193]), (13, [7723, 145601, 1157729]),
        (17, [10711, 78541, 445537, 1970641, 6503113]), (5, [1801, 795601]), (3, [321301]),
        (3, [93151, 48438001]), (3, [496215721]),
    ],
    2449: [
        (5, [41]), (7, [29, 113]), (3, [3361]), (5, [701, 6301]), (2, [1601]),
        (13, [1951, 8737]), (3, [81901]), (3, [262657]), (17, [383521, 27541, 1327, 572833]),
        (29, [2089, 168781, 316681, 5279]),
    ],
    6525: [
        (2, [257]), (3, [7]), (3, [109]), (7, [29, 5419]), (11, [3169, 30493]),
        (13, [79, 313, 224771]), (23, [178481, 217351]), (17, [409, 9283, 394129]),
        (5, [11, 673201]), (5, [340801, 1051]), (19, [419, 41801, 217361]),
    ],
}


def primes_to(n):
    tab = bytearray(b"\1")*(n+1)
    tab[:2] = b"\0\0"
    for p in range(2, isqrt(n)+1):
        if tab[p]:
            tab[p*p::p] = bytes((n-p*p)//p+1)
    return [i for i in range(n+1) if tab[i]]


def divisors(n):
    out = [1]
    for p in primes_to(80):
        before, t = len(out), 1
        while n%p == 0:
            n //= p
            t *= p
            out.extend(a*t for a in out[:before])
    assert n == 1
    return sorted(d for d in out if d%2 == 0 and d < 10**6)


def endpoints(k):
    return 6 << (k-2), 7 << (k-2)


def generate(k):
    # The search uses logs, Fermat screening and Euler's criterion. Its output
    # is untrusted. The checker below does not depend on this search.
    A, H = endpoints(k)
    steps = STARTS[k].copy()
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
            e = int((k+log2(.75))/log2(p))
            if (k+log2(.75))%log2(p) > .37 or not (2*p**e <= A and H <= 3*p**e):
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


def check_band(p, A, H):
    # Largest e with p^e <= A/2, by integer comparisons only.
    low, high = 0, A.bit_length()//(p.bit_length()-1)+1
    while high-low > 1:
        mid = (low+high)//2
        if 2*p**mid <= A:
            low = mid
        else:
            high = mid
    require(low > 0 and 2*p**low <= A and H <= 3*p**low, p, low)
    return low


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


def verify(steps, k):
    A, H = endpoints(k)
    u, digits, rows = 8, 0, []
    for r, ps in steps:
        require(r >= 2 and ps, r)
        # Valid for composite r as well. Include a = 0.
        squares = {a*a%r for a in range(r)}
        live = [j for j in range(1, r) if (1+u*j)%r in squares]
        digits += len(live)
        for p in ps:
            check_prime(p)
            check_band(p, A, H)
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


def lean_blocks(steps):
    """Encode the 328 table in decreasing digit order for the Lean decoder."""
    A, H = endpoints(328)
    u = 8
    lines, chain = [], ["  have h0 : Forced A H 8 := .start"]
    for i, (r, ps) in enumerate(steps, 1):
        squares = {a*a%r for a in range(r)}
        data = 0
        for j in range(1, r):
            data <<= 34
            if (1+u*j)%r not in squares:
                continue
            p = next(q for q in ps if pow(3*(1+pow(2, 1+u*j, q)), q//2, q) == q-1)
            e = check_band(p, A, H)
            require(e < 256 and p < 2**26, p, e)
            data += 256*p+e
        lines.extend([f"private theorem row{i} : Covers A H {u} {r} :=",
                      f"  cover 0x{data:x} (by decide +kernel) (by decide +kernel)", ""])
        u *= r
        chain.append(f"  have h{i} : Forced A H {u} := Forced.step h{i-1} row{i}")
    lines.append(f"theorem chain : Forced (6*2^326) (7*2^326) {u} := by")
    return "\n".join([*lines, *chain, f"  exact h{len(steps)}", ""])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--k", type=int, choices=STARTS, default=6525)
    parser.add_argument("--lean-rows", type=Path, help="write the Lean table for k=328")
    parser.add_argument("--read", type=Path)
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    if args.lean_rows and args.k != 328:
        parser.error("--lean-rows requires --k 328")
    if args.read:
        data = [list(map(int, line.split())) for line in args.read.read_text().splitlines()]
        steps = [(row[0], row[1:]) for row in data]
    else:
        steps = generate(args.k)
    verify(steps, args.k)
    if args.lean_rows:
        args.lean_rows.write_text(lean_blocks(steps))
    if args.write:
        args.write.write_text("".join(" ".join(map(str, [r, *ps]))+"\n" for r, ps in steps))


if __name__ == "__main__":
    main()
