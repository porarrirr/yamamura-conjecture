"""Project a nonsplit leading harmonic band to a truncated Cauchy column."""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb, factorial, gcd, prod


def certificate(t, b, include_odd=False):
    """Prime p>b with simultaneous vanishing divides both returned integers."""
    q, r = divmod(b, t)
    assert t >= 2 and 2 <= q < t and r > 0
    values = [Fraction(prod(i + k*t for k in range(q)), i + q*t)
              if i <= r else Fraction(0) for i in range(1, t+1)]
    differences = [sum((-1)**(q-j)*comb(q,j)*values[L+j] for j in range(q+1))
                   for L in range(t-q)]
    A = gcd(*(v.numerator for v in differences))

    def weight(j):
        # N interpolates -values on 1..q; at x=-jt only coefficient j survives.
        x = -j*t
        numerator = -sum(values[i-1] * Fraction(
            prod(x-k for k in range(1,q+1) if k != i),
            (-1)**(q-i) * factorial(i-1) * factorial(q-i))
            for i in range(1,q+1))
        return numerator / prod(x+k*t for k in range(q) if k != j)

    W = weight(q-1)
    B = (weight(q-2) - W**2).numerator
    if include_odd:
        row, length = (1,q+1) if q%2==0 else (t,q)
        C = sum(W**(length-1-j) / (row+t*j) for j in range(length))
        assert C > 0
        return A,B,C.numerator
    return A, B


def trivial_cut(t, b):
    q, r = divmod(b,t)
    # Singleton row, all-short Cauchy block, or all-long Cauchy block.
    return q < 2 or t-r >= q or r >= q+1


def rough_part(x, bound, low_support=None):
    """Remove all prime support <= bound without factoring any larger part."""
    x = abs(x)
    if x == 0:
        return 0
    L = factorial(bound) if low_support is None else low_support
    while (g := gcd(L,x)) > 1:
        x //= g
    return x


def poly(t, b, row, p):
    return [pow(k,-1,p) for k in range(row,b+1,t)]


def evalpoly(coeffs, y, p):
    out = 0
    for c in reversed(coeffs):
        out = (out*y+c) % p
    return out


def batch_certificates(t, q):
    """Accumulate the same certificates as r increases; all weights are fixed."""
    diff = [Fraction(0)] * (t-q)
    coeff = [(-1)**(q-j) * comb(q,j) for j in range(q+1)]
    weights = [Fraction(0), Fraction(0)]
    jset = [q-2, q-1]
    xs = [-j*t for j in jset]
    scales = [Fraction(-prod(x-k for k in range(1,q+1)),
                       prod(x+k*t for k in range(q) if k!=j))
              for x,j in zip(xs,jset)]
    for r in range(1,q+1):
        value = Fraction(prod(r+k*t for k in range(q)), r+q*t)
        for L in range(max(0,r-1-q), min(t-q,r)):
            diff[L] += coeff[r-1-L] * value
        scale = value / ((-1)**(q-r) * factorial(r-1) * factorial(q-r))
        for idx,x in enumerate(xs):
            weights[idx] += scales[idx]*scale/(x-r)
        b = t*q+r
        if not trivial_cut(t,b):
            A = gcd(*(v.numerator for v in diff))
            B = (weights[0]-weights[1]**2).numerator
            yield b,A,B


def primes_through(n):
    flags = bytearray(b"\x01") * (n+1)
    for p in range(2,n+1):
        if flags[p]:
            yield p
            if p*p <= n:
                flags[p*p::p] = bytes((n-p*p)//p+1)


def check(t_max, progress=False):
    primes = list(primes_through(t_max*t_max))
    tested = finite_left = geometric_left = 0
    observations = []
    for t in range(3,t_max+1,2):
        j, low_support = 0, 1
        for q in range(2,t):
            for b,A,B in batch_certificates(t,q):
                if t <= 15:
                    assert (A,B) == certificate(t,b)
                while j < len(primes) and primes[j] <= b:
                    low_support *= primes[j]
                    j += 1
                tested += 1
                if rough_part(A,b,low_support) != 1:
                    finite_left += 1
                g = rough_part(gcd(A,B),b,low_support)
                if g != 1:
                    geometric_left += 1
                    observations.append((t,b,g))
        if progress and (t == t_max or t%10 == 1):
            print(f"through t={t}: {tested} mixed, {finite_left} rank-only survivors,"
                  f" {geometric_left} geometric survivors", flush=True)
    print("mixed rows tested:", tested)
    print("not excluded by all finite differences alone:", finite_left)
    print("not excluded after adding one geometric equality:", geometric_left)
    print("first remaining (t,b,rough gcd):", observations[:15])
    return tested, finite_left, geometric_left


def verify_strict_control():
    t, b, p, d = 5, 22, 61, 25
    A, B, C = certificate(t,b,include_odd=True)
    assert (A,B) == (36112,-15425922311354)
    assert A % p == 0 and B % p != 0 and C % p != 0 and rough_part(gcd(A,B),b) == 1
    # Verify that rank deficiency really occurs, by ordinary field elimination.
    mat = [[pow(i+t*j,-1,p) if i+t*j<=b else 0 for j in range(5)]
           for i in range(1,6)]
    rank = 0
    for j in range(5):
        idx = next((i for i in range(rank,5) if mat[i][j]),None)
        if idx is None:
            continue
        mat[rank],mat[idx] = mat[idx],mat[rank]
        scale = pow(mat[rank][j],-1,p)
        mat[rank] = [x*scale%p for x in mat[rank]]
        for i in range(rank+1,5):
            c = mat[i][j]
            mat[i] = [(a-c*z)%p for a,z in zip(mat[i],mat[rank])]
        rank += 1
    assert rank == 4

    # Directly divide the original (ungrouped) band polynomial by X^5-y.
    # All four y give the possible degree-five factors of Phi_25 mod 61.
    ys = [y for y in range(2,p) if pow(y,5,p) == 1]
    assert len(ys) == 4 and (p-1)%d != 0 and (p**5-1)%d == 0
    for y in ys:
        v = [0]+[pow(j,-1,p) for j in range(1,b+1)]
        for j in range(len(v)-1,t-1,-1):
            v[j-t] = (v[j-t]+y*v[j])%p
        assert any(v[:t])
    s, k, e = 3961507805, 63, 10
    n = s*s
    assert s%2==1 and n%d==0
    assert 6*2**k <= 4*n < 7*2**k
    assert b*p**e <= n < (b+1)*p**e and (b+1)*p**e < p**(e+1)
    print("strict Q3 rank-deficient control:", s, n, t, b, p, rank)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--t-max",type=int,default=31)
    parser.add_argument("--progress",action="store_true")
    args = parser.parse_args()
    verify_strict_control()
    check(args.t_max,args.progress)
