"""Exact checks for harmonic-block-average.md, independent of earlier scripts."""
from math import comb, factorial, gcd, isqrt, lcm, prod
from platform import machine, python_version, system
from time import monotonic

import flint
from flint import fmpz, fmpz_mat as Mat, fmpz_poly as Poly


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def floor_log(x, q):
    lo, hi = 0, int(x.bit_length()) + 1
    while hi > lo + 1:
        mid = (hi + lo) // 2
        if fmpz(q)**mid <= x:
            lo = mid
        else:
            hi = mid
    return lo


def row_sums(A):
    return [sum(map(abs, row)) for row in A.tolist()]


def arithmetic(q):
    n, d = q*q, q*(q-1)
    L = lcm(*range(1, n+1))
    phi = Poly([int(i % q == 0) for i in range(d+1)])
    X = Poly([0, 1])
    A = Poly([L] + [L//j for j in range(1, n+1)])
    # Multiplication on the full power basis, followed by a rational solve.
    col = A % phi
    cols = []
    for _ in range(d):
        cols.append([col[i] for i in range(d)])
        col = (X * col) % phi
    U = Mat(cols).transpose()
    R = U.det()
    assert R == A.resultant(phi) and L**d <= 2*q*R and R <= L**d
    c = Mat([[int(i == 0)] for i in range(d)])
    v = U.solve(c)
    e = fmpz(lcm(*(int(w.denom()) for w in v.entries())))
    y = Mat([[w.numer() * (e//w.denom())] for w in v.entries()])
    assert U*y == c*e and R % e == 0 and e % q and y[0, 0] % q
    assert all(L*abs(w) <= 8*e for w in y.entries())
    K = max(row_sums(U))
    B = 2**(sum(prime(p) and (q-1) % p == 0 for p in range(2, q))-1)
    return n, d, L, phi, A, U, R, y, e, K, B


def positive_moments(q, data):
    n, d, L, phi, A, U, R, y, e, K, B = data
    yp = list(y.entries()) + [fmpz(0)]*q
    w = [yp[j+q] - yp[j] for j in range(1, d)]
    # Recover the same differences by inverting on all n-th roots.
    Q = flint.fmpq_poly
    g, h, _ = Q(A).xgcd(Q([-1] + [0]*(n-1) + [1]))
    assert g == 1
    assert all((h[j+q]-h[j])*e == w[j-1] for j in range(1, d))
    # Sylvester's criterion for the positive functional on squares.
    count = min(d//2, 8)
    for a in range(1, count+1):
        H = Mat([[w[i+j] for j in range(a)] for i in range(a)])
        assert H.det() > 0
    M1 = 1
    for p in range(2, n+1):
        if prime(p) and p != q:
            t = p**floor_log(n, p)
            if 2*t > n:
                M1 *= p
                assert R % p
                assert all((yp[i] - int(i == n-t)*yp[n-t]) % p == 0
                           for i in range(d))
    assert all(w[j-1] % M1 == 0 for j in range(n//2+1, d))
    # Matrix of the weighted moments, scaled by e/(L M1).
    a = (n-1)//4
    r = max(1, n//10)
    b = d//2-a-r
    assert b >= 0 and 2*a+2*b+2*r-2 == d-2 and 2*(2*a+1) > n
    m = [sum((-1)**i*comb(2*b, i)*w[2*a+j+i] for i in range(2*b+1))
         for j in range(2*r-1)]
    assert all(z % M1 == 0 for z in m)
    Z = Mat([[m[i+j]//M1 for j in range(r)] for i in range(r)])
    det_z = Z.det()
    assert det_z > 0

    # Check the beta determinant by rational elimination as well as factorials.
    fac = [fmpz(factorial(i)) for i in range(2*n+2)]
    moments = [flint.fmpq(fac[2*a+i]*fac[2*b], fac[2*a+2*b+i+1])
               for i in range(2*r-1)]
    gram = flint.fmpq_mat([[moments[i+j] for j in range(r)] for i in range(r)])
    det_g = prod(flint.fmpq(fac[i]*fac[2*a+i]*fac[2*b+i], fac[2*a+2*b+r+i])
                 for i in range(r))
    assert gram.det() == det_g
    upper = (64*n**3)**r*(1+9*49**n)*det_g
    assert (L*M1)**r*det_z*upper.denom() <= e**r*upper.numer()
    print(f"q={q} moments={len(w)} positive_minors={count} r={r} "
          f"det_bits={det_z.bit_length()} C={R//e}", flush=True)


def prefix_basis(q, N, y, D):
    d = y.nrows()
    inv0 = pow(int(y[0, 0] % N), -1, int(N))
    # The search uses only y/y_0 = v/v_0 modulo this prefix.
    P = Mat(d, d)
    for j in range(d):
        P[j, j] = 1
        P[j, 0] = N if j == 0 else -(inv0*y[j, 0] % N)
    S = P.lll(delta=0.99)
    assert abs(S.det()) == N and all(a % N == 0 for a in (S*y).entries())
    rows = S.tolist()
    U = Mat(rows[:-1])
    gram = (U*U.transpose()).det()
    assert gram > 0
    # ell^2 = N^2 / gram. Only the three admissibility inequalities matter.
    norms = row_sums(S)
    assert max(norms[:-1]) <= D
    assert norms[-1]**2*gram <= (2*d)**2*max(D**2*gram, N**2)
    assert max(row_sums(S.inv())) <= d*2**d
    return S, N*N > gram*D*D


def intervals(q, data):
    n, d, L, phi, A, U, R, y, e, K, B = data
    D = d*K
    Y2 = sum(a*a for a in y.entries())
    assert K*K*Y2 >= e*e
    width = B*n
    t = floor_log(fmpz(L)**(d-1), q)
    # First the actual partition, then continue beyond t to test the stopping rule.
    blocks = [width]*(t//width) + ([t % width] if t % width else [])
    cut = len(blocks)
    blocks.extend([width]*5)
    S = Mat([[int(i == j) for i in range(d)] for j in range(d)])
    N, W = fmpz(1), fmpz(1)
    stop, frozen, initial = None, 0, 0
    for i, k in enumerate(blocks, 1):
        m = fmpz(q)**k
        prev = S
        z = prev*y
        assert all(w % N == 0 for w in z.entries())
        old = N
        N *= m
        if stop is None:
            S, trigger = prefix_basis(q, N, y, D)
            assert trigger == (N*N > D*D*Y2)
            if trigger:
                stop = i
            else:
                initial += 1
        else:
            rows = prev.tolist()
            rows[-1] = [a*m for a in rows[-1]]
            S = Mat(rows)
            frozen += 1
            assert all(w == 0 for w in z.entries()[:-1]) and abs(z[d-1, 0]) == old
        Tq = S * prev.inv()
        assert all(a.denom() == 1 for a in Tq.entries())
        T = Mat([[a.numer() for a in row] for row in Tq.tolist()])
        assert abs(T.det()) == m and T*prev == S
        assert all(w % N == 0 for w in (T*z).entries())
        norm = max(row_sums(T))
        if stop is None:
            assert norm <= 2*d*d*2**d*D
        elif stop == i:
            assert norm <= 2*d*d*2**d*D*m
        else:
            assert norm == m
        if stop is not None:
            sy = (S*y).entries()
            assert all(a == 0 for a in sy[:-1]) and abs(sy[-1]) == N
        W *= norm
        if i == cut:
            assert R//e < 8*q*W
            print(f"q={q} t={t} width={width} blocks={cut} "
                  f"bound_bits={(8*q*W).bit_length()}", flush=True)
    assert stop is not None and frozen > 0
    print(f"  extended pre={initial} crossing={stop} terminal={frozen}", flush=True)


def prescribed_blocks(q, data):
    n, d, L, phi, A, U, R, y, e, K, B = data
    t = floor_log(fmpz(L)**(d-1), q)
    r, g = 32*B, fmpz(q)**12
    m, count = g**r, t//(12*r)
    T = Mat(r, r)
    T[0, r-1] = g
    for i in range(1, r):
        T[i, i-1], T[i, i] = g, -1
    assert abs(T.det()) == m
    # Compute a primitive Bezout row and reduce its multiples modulo U.
    u, a = [], 0
    for w0 in y.entries():
        w = int(w0)
        nxt = gcd(a, w)
        c = pow(a//nxt, -1, abs(w//nxt)) if w else 1
        u = [c*z for z in u] + [(nxt-c*a)//w if w else 0]
        a = nxt
    assert a == 1 and (Mat([u])*y)[0, 0] == 1
    lam = U.transpose().solve(Mat([u]).transpose())
    scaled = [int(z.numer()*(R//z.denom()) % R) for z in lam.entries()]
    assert all(R % z.denom() == 0 for z in lam.entries())
    k = 0
    while k < count and m**(k+1) < e*(g-1)**(k+1):
        k += 1
    for take in sorted({k, k//2}):
        target = Mat([[int(i == 0)] for i in range(r)])
        z = target
        for _ in range(take):
            p = [fmpz(0)]*r
            p[-1] = m*z[0, 0]//g
            for i in range(r-1, 0, -1):
                p[i-1] = (p[i]+m*z[i, 0])//g
            znew = Mat([[w] for w in p])
            assert T*znew == z*m
            z = znew
        assert all(0 <= w < e for w in z.entries()) and any(w % 2 for w in z.entries())
        coeff = Mat([[(w*b) % R for b in scaled] for w in z.entries()])
        raw = coeff*U
        assert all(w % R == 0 for w in raw.entries())
        mix = Mat([[w//R for w in row] for row in raw.tolist()])
        assert max(row_sums(mix)) <= d*K and mix*y == z
        for _ in range(take):
            assert z[0, 0] % q
            assert all((z[i, 0]-g**i*z[0, 0]) % m == 0 for i in range(r))
            step = T*z
            assert all(w % m == 0 for w in step.entries())
            z = Mat([[w//m] for w in step.entries()])
        assert z == target
        W = (g+1)**take*fmpz(q)**(t-12*r*take)
        assert R//e <= 8*q*d*K*W
        print(f"  prescribed q={q} full={count} optimal={take} suffix={count-take}")


def small_rank(q, data):
    from itertools import product
    n, d, L, phi, A, U, R, y, e, K, B = data
    w = [int(y[j+q, 0] if j+q < d else 0)-int(y[j, 0]) for j in range(1, d)]
    # Certify a saturated integer kernel basis by an invertible lift.
    aug = Mat([[int(i == j) for i in range(d-1)] + [10**8*w[j]]
               for j in range(d-1)])
    red, trans = aug.lll(transform=True)
    assert trans*aug == red and abs(trans.det()) == 1
    ker = Mat([row[:-1] for row in red.tolist() if row[-1] == 0])
    assert ker.nrows() == d-2
    left = (ker*ker.transpose()).inv()*ker
    for h in (4, 6000, 12000, 18000):
        bounds = [int(x.numer()//x.denom()) for x in row_sums(left*h)]
        zero = []
        for coeff in product(*(range(-k, k+1) for k in bounds)):
            p = (Mat([list(coeff)])*ker).entries()
            if max(map(abs, p)) <= h:
                assert sum(x*z for x, z in zip(w, p)) == 0
                zero.append(p)
        mat = Mat([list(p) for p in zero])
        rank = mat.rank()
        free = []
        for j in range(d-1):
            row = [int(j == i) for i in range(d-1)]
            ext = Mat(mat.tolist()+[row])
            if ext.rank() > mat.rank():
                free.append(j)
                mat = ext
        assert all(not any(p) or any(x and i not in free for i, x in enumerate(p))
                   for p in zero)
        size = (h+1)**(d-1-rank)
        assert (size-1)*L <= 32*(d-1)*h*e
        if size <= 10000:
            vals = {sum(w[j]*a for j, a in zip(free, p))
                    for p in product(range(h+1), repeat=len(free))}
            assert len(vals) == size
        print(f"  q={q} H={h} zero_rows={len(zero)} rank={rank} distinct={size}")


if __name__ == "__main__":
    start = monotonic()
    print(system(), machine(), python_version(), flint.__version__, flint.__FLINT_VERSION__)
    for p in (3, 5, 7, 11, 13):
        sample = arithmetic(p)
        positive_moments(p, sample)
        if p <= 7:
            intervals(p, sample)
        if p <= 11:
            prescribed_blocks(p, sample)
        if p == 3:
            small_rank(p, sample)
    print(f"elapsed={monotonic()-start:.2f}s")
