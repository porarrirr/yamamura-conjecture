"""Exact modular Newton-face data and independent lifted-root/discriminant checks."""

from fractions import Fraction
from math import comb, gcd, lcm
from warnings import filterwarnings

import sympy as sp
from sympy.utilities.exceptions import SymPyDeprecationWarning

filterwarnings("ignore", category=SymPyDeprecationWarning)
X = sp.Symbol("X")


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def mul(a, b, m):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return trim([x % m for x in c])


def mod_monic(a, h, m):
    a = a.copy()
    d = len(h) - 1
    for i in range(len(a) - 1, d - 1, -1):
        x = a[i] % m
        if x:
            for j in range(d):
                a[i - d + j] -= x * h[j]
    return trim([x % m for x in a[:d]])


def power(a, b, h, m):
    ans = [1]
    while b:
        if b & 1:
            ans = mod_monic(mul(ans, a, m), h, m)
        a = mod_monic(mul(a, a, m), h, m)
        b //= 2
    return ans


def chars_poly(a, p):
    return sp.Poly.from_list(list(reversed(a)), X, modulus=p)


def from_poly(a):
    return trim([int(x) for x in a.all_coeffs()[::-1]])


def coefficient_matrix(n, delta, m):
    """Descending Y coefficients of det(YI-(C-TI)G(C)), ascending T."""
    # Monic n(F_n + delta), G = 1 + X + ... + X^(n-1).
    h = [n * (1 + delta) % m] + [n * pow(k, -1, m) % m for k in range(1, n + 1)]
    # Newton sums for the companion C, independent of the derivative transform.
    s = [n]
    for k in range(1, 2 * n):
        v = sum(h[n - j] * s[k - j] for j in range(1, min(k - 1, n) + 1))
        if k <= n:
            v += k * h[n - k]
        s.append(-v % m)
    ts, w = [[]], [1]
    for k in range(1, n + 1):
        w = mod_monic(mul(w, [1] * n, m), h, m)
        moments = [sum(x * s[j + i] for i, x in enumerate(w)) % m for j in range(k + 1)]
        ts.append([comb(k, j) * (-1) ** (k - j) * moments[j] % m for j in range(k, -1, -1)])
    coeffs = [[1]]  # Newton identities applied to the transformed roots.
    for k in range(1, n + 1):
        c = [0] * (k + 1)
        for j in range(1, k + 1):
            for i, a in enumerate(mul(coeffs[k - j], ts[j], m)):
                c[i] += a
        coeffs.append(trim([-a * pow(k, -1, m) % m for a in c]))
    return h, coeffs


def val(u, p, cap):
    if u == 0:
        return cap
    j = 0
    while u % p == 0:
        u //= p
        j += 1
    return j


def recover_faces(coeffs, p, cap, offset=0):
    n = len(coeffs) - 1
    v = [min((val(c, p, cap) for c in a), default=cap) for a in reversed(coeffs)]
    assert v[0] < cap
    hull = []
    for j, t in enumerate(v):
        if t == cap:
            continue
        while len(hull) > 1:
            i0, i1 = hull[-2:]
            if (t - v[i1]) * (i1 - i0) > (v[i1] - v[i0]) * (j - i1):
                break
            hull.pop()
        hull.append(j)

    def row(j, d):
        assert 0 <= d <= v[j] and d < cap
        return chars_poly([u // p**d for u in coeffs[n-j]], p)

    ans = {}
    for lo, hi in zip(hull, hull[1:]):
        depth = Fraction(2 * (v[lo] - v[hi]), hi - lo) - 2*offset
        if depth < (3 if p == 3 else 1):
            continue
        assert depth.denominator == 1 and depth > 0 and (hi - lo) % 2 == 0
        a = int(depth)
        top = row(hi, v[hi])
        const = row(lo, v[lo]).exquo(top)
        D = row(lo + 2, v[lo] - a - 2*offset).exquo(top)
        h = const.exquo(sp.gcd(const, const.diff())).monic()
        c = const.LC()
        assert h.degree() == (hi - lo) // 2 and const == h*h*c
        b = (-c * h.diff()**2 * sp.invert(D, h)).rem(h)
        assert b.resultant(h) != 0
        ans[a] = (h, b)
        for j in range(lo + 1, hi, 2):
            # Coefficient of an odd power in the label face is zero.
            y = Fraction(v[lo]) - Fraction((a+2*offset) * (j - lo), 2)
            assert v[j] > y
    return ans, v[0]


def direct_label(n, delta, p, cap, f):
    """Unramified quotient, root of unity lift independent of Newton faces."""
    m = p**cap
    h = from_poly(f)
    e = p**(cap - 1)
    z = power([0, 1], e * pow(e, -1, n), h, m)
    assert power(z, n, h, m) == [1]
    v = []
    for k in range(n, 0, -1):
        v = v or [0]
        v[0] += pow(k, -1, m)
        v = mod_monic(mul(v, z, m), h, m)
    v = v or [0]
    v[0] = (v[0] + 1 + delta) % m
    a = min(val(c, p, cap) for c in v)
    assert 0 < a < cap
    unit = chars_poly([c // p**a for c in v], p)
    curvature = (-2 * n) * sp.invert(chars_poly([0,-1,1], p), f)
    return a, (unit * curvature).rem(f)


def legendre(x, p):
    return int(sp.legendre_symbol(int(x) % p, p))


def check(n, p, delta=0, cap=7, exact=True):
    assert p > n and p % 2 and n % 2 and sp.isprime(p)
    hP, coeffs = coefficient_matrix(n, delta, p**cap)
    faces, v = recover_faces(coeffs, p, cap)
    P = chars_poly(hP, p)
    H = sp.gcd(P, P.diff()).monic()
    R = P.exquo(H**2)
    assert sp.gcd(R, R.diff()).degree() == 0 and sp.gcd(H, R).degree() == 0
    prod_h = chars_poly([1], p)
    csign = legendre(R.discriminant(), p)
    sign = csign
    degree_parity = 0
    degree_rows = []
    curvature_controls = 0
    for a, (ha, b) in faces.items():
        prod_h *= ha
        degree_parity += a * ha.degree()
        sign *= legendre(ha.resultant(b), p)
        for f, mult in sp.factor_list(ha)[1]:
            assert mult == 1
            aa, bb = direct_label(n, delta, p, cap, f)
            assert aa == a and b.rem(f) == bb
            degree_rows.append((a, f.degree(), legendre(f.resultant(bb), p)))
            if f.degree() % 2 == 0 and power([0,1], p**(f.degree()//2) + 1,
                                             from_poly(f), p) == [1]:
                curved = legendre(f.resultant(chars_poly([1,-1], p)), p)
                assert curved == (-1)**((p**(f.degree()//2) + 1)//2)
                curvature_controls += 1
    assert prod_h == H and degree_parity == v
    # Completely independent rational integer resultant when the control is small.
    if exact:
        L = lcm(*range(1, n + 1))
        A = sp.Poly.from_list([L//k for k in range(n, 0, -1)] + [L*(1+delta)], X)
        G = sp.Poly.from_list([1] * n, X)
        d = int(A.resultant(G)) * n * (-1)**(n*(n-1)//2)
        vv = val(d, p, 10000)
        assert vv == v and legendre(d // p**vv, p) == sign
    # Independent sign of the distinct residual factors; Hensel factorization terms
    # give the same signed quadratic classes without using a global discriminant.
    fact_sign = (-1)**sum(f.degree()-1 for f,e in sp.factor_list(R)[1])
    assert fact_sign == csign
    return v,sign,csign,sorted(degree_rows),curvature_controls


def newton_moment_matrix(n, p, cap, delta=0, mode="moment"):
    """Companion of the integral scaling p^e X, and a truncated moment pencil."""
    e, w = 0, p
    while w <= n:
        e += 1
        w *= p
    loss = sum(val(j, p, cap) for j in range(1, n + 1))
    high = p**(cap + loss)
    h = []
    for j in range(n + 1):
        v = val(j,p,cap) if j else 0
        nn = n*(1+delta) if j == 0 else n
        h.append(nn*pow(p,e*(n-j)-v,high)*pow(j//p**v if j else 1,-1,high) % high)
    s = [n]
    for k in range(1, 2*n):
        u = sum(h[n-j]*s[k-j] for j in range(1, min(k-1,n)+1))
        if k <= n:
            u += k*h[n-k]
        s.append(-u % high)
    power2 = n-1 if p>n else w-1
    assert power2 % 2 == 0
    exponent = power2//2
    G = [pow(p,e*(n-1-j),high) for j in range(n)]
    a, ts = [1], [[]]
    for k in range(1,n+1):
        a = mod_monic(mul(a,G,high), h, high)
        if mode == "linear":
            ts.append([sum(a[i]*s[i+k-j] for i in range(len(a))) *
                       comb(k,j) * pow(-p**e,j,high) % high for j in range(k+1)])
        elif mode == "untwisted":
            ts.append([sum(a[i]*s[i] for i in range(len(a))) % high])
        else:
            assert p>n
            ts.append([sum(a[i]*s[i+j] for i in range(len(a))) *
                       comb(exponent*k,j) * (-1)**j % high for j in range(n)])
    qs, precision = [[1]], cap+loss
    for k in range(1,n+1):
        v = val(k,p,cap)
        big, small = p**precision, p**(precision-v)
        lim = k+1 if mode=="linear" else (1 if mode=="untwisted" else n)
        acc = [0]*lim
        for j in range(1,k+1):
            for i, x in enumerate(mul(qs[k-j],ts[j],big)[:lim]):
                acc[i] += x
        coeffs = []
        for x in acc:
            x %= big
            assert x % p**v == 0
            coeffs.append(-(x//p**v)*pow(k//p**v,-1,small) % small)
        qs.append(trim(coeffs))
        precision -= v
    return [[x % p**cap for x in q] for q in qs], e, power2


def solve(A, b, p):
    A = [[int(x) % p for x in row] + [int(z) % p] for row,z in zip(A,b)]
    for j in range(len(A)):
        i = next(i for i in range(j,len(A)) if A[i][j])
        A[i],A[j] = A[j],A[i]
        u = pow(A[j][j],-1,p)
        A[j] = [x*u % p for x in A[j]]
        for i in range(len(A)):
            if i != j:
                u=A[i][j]
                A[i] = [(x-u*y) % p for x,y in zip(A[i],A[j])]
    return [row[-1] for row in A]


def decode_moments(ms, p):
    ell = len(ms)//2
    coeff = solve([[ms[j+k] for k in range(ell)] for j in range(ell)],[-v for v in ms[ell:]],p)
    h = chars_poly(coeff+[1],p)
    B = chars_poly([sum(int(h.nth(k+j+1))*ms[j] for j in range(ell-k)) % p
                    for k in range(ell)],p)
    assert sp.gcd(h,h.diff()).degree() == 0
    b = (B*sp.invert(h.diff(),h)).rem(h)
    assert sp.gcd(h,b).degree() == 0
    return h,b


def extract_moment_faces(qs,n,p,cap,e,power2):
    # At every vertex the T=0 coefficient is a unit after normalization:
    # keep the constant term of the numerator series to locate the same hull.
    v = [val(a[0] if a else 0,p,cap) for a in reversed(qs)]
    hull=[]
    for j,t in enumerate(v):
        if t == cap:
            continue
        while len(hull)>1:
            i0,i1=hull[-2:]
            if (t-v[i1])*(i1-i0)>(v[i1]-v[i0])*(j-i1):
                break
            hull.pop()
        hull.append(j)
    ans={}
    right=0
    for lo,hi in zip(hull,hull[1:]):
        dep = Fraction(2*(v[lo]-v[hi]),hi-lo)-2*e*n
        if dep < (3 if p==3 else 1):
            continue
        assert dep.denominator==1 and (hi-lo)%2==0
        a=int(dep)
        ell=(hi-lo)//2
        right=hi
        assert v[hi]<cap
        v2=v[hi]+2*e*n+a
        assert v2<cap and all(x%p**v2==0 for x in qs[n-hi+2])
        top=[x//p**v[hi] % p for x in qs[n-hi]]
        v2row=[-x//p**v2 % p for x in qs[n-hi+2]]
        q,ms=[],[]
        for j in range(2*ell):
            tail=sum(q[k]*top[j-k] for k in range(j) if j-k<len(top))
            coeff=(v2row[j] if j<len(v2row) else 0)-tail
            q.append(coeff*pow(top[0],-1,p)%p)
            ms.append(q[-1]*pow((-1)**j*comb(power2,j),-1,p)%p)
        ans[a]=decode_moments(ms,p)
    return ans,right,v[right],qs[n-right][0]//p**v[right] % p


def moment_check(n,p,delta=0,expected_faces=None,cap=None):
    e=0
    while p**(e+1)<=n:
        e+=1
    cap=cap or n*n*e+25
    if p>n:
        qs,e,power2=newton_moment_matrix(n,p,cap,delta)
        faces,j,sh_v,sh_unit=extract_moment_faces(qs,n,p,cap,e,power2)
    else:
        qs,e,_=newton_moment_matrix(n,p,cap,delta,"linear")
        faces,_=recover_faces(qs,p,cap,e*n)
        j=2*sum(h.degree() for h,b in faces.values())
        us,_,_=newton_moment_matrix(n,p,cap,delta,"untwisted")
        sh_v=val(us[n-j][0],p,cap)
        sh_unit=us[n-j][0]//p**sh_v % p
    if expected_faces is not None:
        assert faces==expected_faces
    V=sh_v-e*(n-1)*(n-j)
    U=(-1)**(n*(n-1)//2+n-j)*pow(n,n,p)*sh_unit
    for a,(h,b) in faces.items():
        V+=a*h.degree()
        U=U*(-1)**h.degree()*int(h.resultant(b))%p
    # Compare with an exact integer resultant, accounting for its possible p unit scale.
    L=lcm(*range(1,n+1))
    A=sp.Poly.from_list([L//k for k in range(n,0,-1)]+[L*(1+delta)],X)
    G=sp.Poly.from_list([1]*n,X)
    d=int(A.resultant(G))
    v=val(d,p,10**4)
    exact_v=v-e*(n-1)
    unit=(-1)**(n*(n-1)//2)*pow(n,2*n-1,p)*pow(L//p**e,1-n,p)*(d//p**v)
    assert V==exact_v and U%p==unit%p, (n,p,V,exact_v,U%p,unit%p)
    # Independent test of the recovered tame labels, including p<n; evaluate
    # p^e F_n in a quotient using a Teichmueller root and divide after evaluation.
    for a,(ha,b) in faces.items():
        for f,mult in sp.factor_list(ha)[1]:
            assert mult==1
            m=p**(e+a+1); lift=from_poly(f)
            w=p**(e+a)
            z=power([0,1],w*pow(w,-1,n),lift,m)
            v=[]
            for k in range(n,0,-1):
                v=v or [0]
                t=val(k,p,cap)
                v[0]+=p**(e-t)*pow(k//p**t,-1,m)
                v=mod_monic(mul(v,z,m),lift,m)
            v=v or [0]
            v[0]=(v[0]+p**e*(1+delta))%m
            assert all(x%p**(e+a)==0 for x in v)
            u=chars_poly([x//p**(e+a) for x in v],p)
            assert b.rem(f)==(-2*n*u*sp.invert(chars_poly([0,-1,1],p),f)).rem(f)
    return V,U%p,j,[(k,h.degree()) for k,(h,b) in sorted(faces.items())]


def main():
    rows = [(25,31), (21,41), (25,751), (49,61), (49,53),
            (9,13), (9,19), (27,31), (27,109)]
    for n,p in rows:
        print((n,p),check(n,p))
    # Isolated real n=25, p=751 depth-one label. Change ONLY the constant
    # to give depth two with either normalized sign, without changing F' or mod p.
    n,p,z = 25,751, None
    fp = chars_poly([n] + [n*pow(j,-1,p) % p for j in range(1, n+1)], p)
    H = sp.gcd(fp,fp.diff()).monic()
    assert H.degree() == 1
    z = -int(H.nth(0)) % p
    zz = pow(z,p*p,p**3)
    Fz = (1 + sum(pow(zz,j,p**3)*pow(j,-1,p**3) for j in range(1,n+1))) % p**3
    assert Fz % p == 0 and Fz % p**2
    deltas = [(-Fz + u*p*p) % p**3 for u in (1, int(sp.primitive_root(p)))]
    signs = set()
    for delta in deltas:
        assert delta % p == 0
        out = check(n,p,delta)
        print("synthetic isolated",n,p,delta,out)
        assert out[0] == 2 and len(out[3]) == 1 and out[3][0][:2] == (2,1)
        signs.add(out[1])
    assert signs == {-1,1}
    # Coincident angular units do not merge distinct centers.
    for p in (7, 31, 101):
        for d in range(1, min(7,p)):
            z = list(range(1,d+1))
            b = [(3+i%2) % p for i in range(d)]
            h, ans = decode_moments([sum(y*pow(x,j,p) for x,y in zip(z,b)) % p
                                      for j in range(2*d)],p)
            assert h.degree()==d
            assert all(h.eval(x) % p==0 and ans.eval(x)%p==y for x,y in zip(z,b))
    # Below-degree test with both deep pair and nonintegral complement present.
    # At the true n=25, p=11 critical label 9, F has depth zero, so an
    # integral-only constant shift suffices to place it at depth two.
    p=11
    z=pow(9,p**3,p**4)
    F=p+sum((p//p**val(k,p,10))*pow(k//p**val(k,p,10),-1,p**4)*pow(z,k,p**4)
            for k in range(1,26))
    assert F%p==0 and F%p**2!=0
    delta=(-F//p+p*p)%p**3
    out=moment_check(25,11,delta)
    assert out[2:]==(2,[(2,1)])
    print("synthetic below degree",25,11,delta,out)
    for n,p,delta in [(25,31,0),(21,41,0),(25,751,0),(25,751,deltas[1]),
                       (25,11,0),(25,7,0),(21,13,0),(9,5,0),(25,3,0),(49,19,0)]:
        expected=None
        if p>n:
            _, coeffs=coefficient_matrix(n,delta,p**7)
            expected=recover_faces(coeffs,p,7)[0]
        print("moment",n,p,delta,moment_check(n,p,delta,expected))


if __name__ == "__main__":
    main()
