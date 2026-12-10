"""Independent Euler/row rank replay for every root of K=26 and 5 per other block."""
from math import isqrt
from time import monotonic
import resource
import sympy as sp

MASK = (1 << 64) - 1


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            j = row.bit_length() - 1
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
    return len(basis)


def negative(unit, p):
    z = pow(unit, (p-1)//2, p)
    assert z == 1 or z == p-1
    return int(z != 1)


def panel(k):
    N = 1 << k
    d = 7*N//24
    d += 5 - d % 4
    out = []
    while len(out) < 128:
        p = 2*d+1
        if sp.isprime(d) and sp.isprime(p):
            assert 7*N//4 < 3*p and 2*p <= 3*N//2 < p*p
            assert p*p > 7*N//4 and d > isqrt(7*N//4 - 1)
            assert p % 24 == 11 and pow(-2, d, p) == 1
            out.append(int(p))
        d += 4
    return out


def compare_dense(s, p):
    n = s*s
    assert p <= n < p*p and n//p == 2
    x = sp.Symbol("x")
    # Construct p*F_n mod p exactly by evaluating only the surviving terms.
    H = sp.Poly(sum(pow(j//p, -1, p)*x**j for j in range(p,n+1,p)),
                x, modulus=p)
    for m in (s,n):
        G = sp.Poly.from_list([1]*m, x, modulus=p)
        a = int(G.resultant(H)) % p
        b = (1-pow(-2,m,p))*pow(3,-1,p) % p
        assert a == b*pow(2,1-m,p) % p


def main():
    start = monotonic()
    for s,p in [(5,11),(7,19),(23,179)]:
        compare_dense(s,p)
    checks = 0
    digest26 = 0
    tot = 0
    small = list(map(int, sp.primerange(3,500)))
    w = len(small)
    for k in range(26,53):
        N = 1 << k
        lo = (isqrt(3*N//2-1)+1)|1
        hi = isqrt(7*N//4-1)
        size = (hi-lo)//2+1
        tot += size
        roots = range(lo,hi+1,2)
        chosen = roots if k==26 else [roots[i] for i in (0,1,size//2,size-2,size-1)]
        ps = panel(k)
        rows = [sum(negative(l,p)<<j for j,l in enumerate(small)) for p in ps]
        assert rank(rows)==93
        digest=0xcbf29ce484222325
        for s in chosen:
            a = [negative(((1-pow(-2,s,p))*pow(3,-1,p))%p,p) for p in ps]
            b = [negative(((1-pow(-2,s*s,p))*pow(3,-1,p))%p,p) for p in ps]
            assert rank((z|(u<<w)|(v<<(w+1)) for z,u,v in zip(rows,a,b))) == 95
            for coords in (a[:64],a[64:],b[:64],b[64:]):
                z=sum(bit<<i for i,bit in enumerate(coords))
                digest=((digest^z)*0x100000001b3)&MASK
            checks += 1
        if k==26:
            digest26=digest
    assert tot==11241088 and checks==531
    print(f"PASS: K=26 digest {digest26:016x}, {checks} exact rank replays, "
          f"{tot} root counts, 6 dense resultants; "
          f"{monotonic()-start:.3f} s / {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB")


if __name__ == "__main__":
    main()

