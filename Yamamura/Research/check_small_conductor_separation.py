"""Exact local controls for the small conductor separation theorem (Python 3)."""
from math import isqrt

ROOT = 1_306_305
N = ROOT**2
# Coefficients in increasing order. All nontrivial odd indices up to 15.
PHI = {
    3: [1, 1, 1],
    5: [1]*5,
    7: [1]*7,
    9: [1, 0, 0, 1, 0, 0, 1],
    11: [1]*11,
    13: [1]*13,
    15: [1, -1, 0, 1, -1, 1, 0, -1, 1],
}


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p)+1))


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def remainder(a, b, p):
    a = trim([v % p for v in a])
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        i = len(a)-len(b)
        c = a[-1]*inv % p
        for k, x in enumerate(b):
            a[i+k] = (a[i+k] - c*x) % p
        trim(a)
    return a


def resultant(a, b, p):
    if not b:
        return 0
    m, k = len(a)-1, len(b)-1
    if k == 0:
        return pow(b[0], m, p)
    r = remainder(a, b, p)
    if not r:
        return 0
    return (-1)**(m*k)*pow(b[-1], m-len(r)+1, p)*resultant(b, r, p) % p


def signrow(r, j, d):
    # Reduce H_j mod X^b-1 before computing each monic resultant.
    inv = [0] + [pow(i, -1, r) for i in range(1, j+1)]
    row = []
    for b, phi in PHI.items():
        if b > d:
            break
        folded = [sum(inv[i::b]) % r for i in range(b)]
        val = resultant(phi, trim(folded), r)
        row.append(pow(val, (r-1)//2, r))
    return row


def local_choice(d, p):
    assert prime(p) and p > d and pow(-2, d, p) == 1
    assert all(pow(-2, i, p) != 1 for i in range(1, d))
    # p H_j(-2) modulo p^2. The derivative is zero modulo p.
    v = 0
    for i in range(1, 2*p+1):
        c = p*pow(i, -1, p*p) if i % p else pow(i//p, -1, p*p)
        v += c*pow(-2, i, p*p)
    v %= p*p
    assert v == 3*(pow(3, p-1, p*p)-1) % (p*p)
    assert v % p == 0
    u = (v + p*pow(-2, 2*p+1, p*p)*pow(2*p+1, -1, p*p)) % (p*p)
    assert u % p == 0 and (u-v) % (p*p) == (-8*p) % (p*p)
    return 2*p if v else 2*p+1


def main():
    assert 6 <= N // (1 << (N.bit_length()-3)) < 7
    assert ROOT % 2 == 1 and all(N % d == 0 for d in PHI)
    # Check each cyclotomic polynomial by the divisor identity.
    for d in PHI:
        poly = [-1, 1]
        for b in PHI:
            if d % b == 0:
                t = [0]*(len(poly)+len(PHI[b])-1)
                for i, x in enumerate(poly):
                    for k, y in enumerate(PHI[b]):
                        t[i+k] += x*y
                poly = t
        assert poly == [-1]+[0]*(d-1)+[1]
    aux = [3, 11, 43, 19, 683, 2731, 331]
    tests = [568810917677, 71101364779, 19614169637, 43754686301,
             1248305353, 312362581, 2573805497]
    for d, p, r in zip(PHI, aux, tests, strict=True):
        j = 2 if d == 3 else local_choice(d, p)
        assert prime(r) and r > j+1 and j*r <= N < (j+1)*r
        row = signrow(r, j, d)
        assert row == [1]*(len(row)-1)+[r-1]
        # A second check for j=2 uses Phi_d(-2) directly.
        if j == 2:
            v = sum(x*(-2)**i for i, x in enumerate(PHI[d]))
            assert pow(v, (r-1)//2, r) == r-1
        print(d, p, j, r, ''.join('+' if x == 1 else '-' for x in row))
    # The example is not residual. The full sign is checked separately.
    assert 2*7**14 <= N < 3*7**14 and pow(3*(pow(2, N, 7)+1), 3, 7) == 6
    print("Independent subproducts:", (1 << len(PHI))-1, "Full test: 7^14")


if __name__ == "__main__":
    main()
