"""Independent exact gcd and depth controls for the rectangular transform."""
import subprocess
import sys
from flint import nmod_poly
from sympy import isprime, primitive_root


def full_gcd(q, p):
    n = q*q
    inv = [0, 1]
    for j in range(2, n+1):
        inv.append(p-(p//j)*inv[p%j] % p)
    return nmod_poly([1]+inv[1:], p).gcd(nmod_poly([1]*n, p))


def transformed(executable, q, p, lift=False):
    n = q*q
    assert p > n and (p-1) % n == 0 and isprime(p) and isprime(q)
    r = pow(int(primitive_root(p)), (p-1)//n, p)
    run = subprocess.run([executable, str(q), str(p), str(r)] + (["2"] if lift else []),
                         capture_output=True, check=True, text=True)
    return {int(line.split()[1]): (int(line.split()[-1]) if lift else None)
            for line in run.stdout.splitlines() if line.startswith("root ")}


def exact_digit(q, p, x):
    n = q*q
    M = p*p
    lift = pow(x, p, M)
    assert lift % p == x and pow(lift, n, M) == 1
    v = 0
    for j in range(n, 0, -1):
        v = (v*lift+pow(j, -1, M)) % M
    v = (v*lift+1) % M
    assert v % p == 0
    return v//p


if __name__ == "__main__":
    exe = sys.argv[1]
    for q, p in [(3, 19), (3, 1531), (5, 101), (5, 751), (7, 197), (11, 727), (13, 677),
                 (17, 3469), (29, 10093), (953, 9082091), (953, 10898509)]:
        r = set(transformed(exe, q, p))
        fs = full_gcd(q, p).factor()[1]
        assert all(f.degree() == e == 1 for f,e in fs)
        s = {-int(f[0]) % p for f,_ in fs}
        assert r == s
        if r:
            assert transformed(exe, q, p, True) == {x: exact_digit(q,p,x) for x in r}
        if (q,p)==(953,9082091):
            assert r == {6048412} and exact_digit(q,p,6048412) == 3292148
        print(q,p,sorted(r),flush=True)
