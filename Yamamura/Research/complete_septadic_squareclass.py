"""Exact integer certificates for the candidate complete 7-adic classification.
Python >=3.8; no external dependencies. No Lean verification claimed.
"""
from math import isqrt

P = 7


def vp(x):
    assert x != 0
    v = 0
    while x % P == 0:
        v += 1
        x //= P
    return v


def logp(n):
    e, q = 0, 1
    while q * P <= n:
        e, q = e + 1, q * P
    return e


def harmonic_scaled_at(indices, precision=10):
    """Return residues p^e h_k modulo p^precision, e=floor(log_p max(indices))."""
    targets = set(indices)
    n = max(targets)
    e = logp(n)
    mod = P ** precision
    total = 0
    out = {}
    for k in range(1, n + 1):
        b = vp(k)
        u = k // P**b
        total = (total + P**(e-b) * pow(u, -1, mod)) % mod
        if k in targets:
            out[k] = total
    return e, out


def harmonic_scaled_fast(n, precision):
    """Compute 7^floor(log_7 n) H_n mod 7^precision by splitting
    denominators into 7-power layers. Unit inverse sums over full
    periods vanish modulo 7^r, leaving only the final partial period.
    """
    mod = P**precision
    total = 0
    j = logp(n)
    while n:
        if j < precision:
            period = P**(precision-j)
            u = sum(pow(i, -1, period) for i in range(1, n%period+1) if i%P)
            total = (total+P**j*u)%mod
        n //= P
        j -= 1
    return total


def harmonic_tree():
    """Each level exhausts children of all positive-valuation nodes."""
    expected = [{6: 2}, {42: 1, 48: 1}, {295: 1, 299: 1, 337: 1, 341: 1},
                {2096: 1, 2390: 1}, {14675: 1, 16731: 1, 16735: 1},
                {102728: 1}, {}]
    level = list(range(1, P))
    odd_units = {}
    for want in expected:
        e = logp(max(level))
        precision = e+3
        residues = {k: harmonic_scaled_fast(k, precision) for k in level}
        # Independent direct summation of all terms at each level.
        direct_e, direct = harmonic_scaled_at(level, precision)
        assert direct_e == e and direct == residues
        assert all(r != 0 for r in residues.values()), 'insufficient precision'
        got = {k: vp(r)-e for k, r in residues.items() if vp(r)>e}
        assert got == want, (got, want)
        for k, v in got.items():
            assert isqrt(k)**2 != k
            if k % 2:
                assert v == 1 and k % P
                odd_units[k] = residues[k] // P**(e+1) % P
        level = [P*k+r for k in got for r in range(P)]
    assert not level
    assert odd_units == {295:3, 299:4, 337:5, 341:4, 14675:4, 16731:5, 16735:5}
    assert all(u != P-1 for u in odd_units.values())
    return odd_units


def det_mod(matrix, mod):
    """Row elimination modulo p^K, allowing nonunit pivots; exact."""
    a = [list(row) for row in matrix]
    size = len(a)
    det = 1
    for j in range(size):
        candidates = [(vp(a[i][j]),i) for i in range(j,size) if a[i][j]]
        if not candidates:
            return 0
        v, i = min(candidates)
        if i != j:
            a[i],a[j] = a[j],a[i]
            det = -det
        pivot = a[j][j]
        det = det*pivot % mod
        if det == 0:
            return 0
        pv = P**v
        inv = pow(pivot//pv,-1,mod//pv)
        for i in range(j+1,size):
            assert a[i][j] % pv == 0
            factor = (a[i][j]//pv)*inv % (mod//pv)
            if factor:
                for k in range(j+1,size):
                    a[i][k] = (a[i][k]-factor*a[j][k]) % mod
            a[i][j]=0
    return det % mod


def resultant_quotient(n, order, precision):
    """Direct multiplication determinant Res(G_order, p^e F_n) mod p^K.
    order divides n. Uses cyclic coefficients, then x^(order-1)=-G_(order-1).
    Does not use the claimed valuation/character or harmonic tree.
    """
    assert n % order == 0
    mod = P**precision
    e = logp(n)
    coeff = [0]*order
    coeff[0] = P**e % mod
    for k in range(1,n+1):
        b = vp(k)
        coeff[k%order] = (coeff[k%order]+P**(e-b)*pow(k//P**b,-1,mod)) % mod
    size=order-1
    mat = [[(coeff[(i-j)%order]-coeff[(order-1-j)%order]) % mod
            for j in range(size)] for i in range(size)]
    return det_mod(mat,mod)


def monic_B(m):
    # H_m = (1/m) X B_m. Ascending coefficients.
    return [m*pow(i,-1,P)%P for i in range(1,m+1)]


def mul_x(a,b):
    """Multiply by x in F_7[x]/(monic b)."""
    lead=a[-1]
    return [((a[i-1] if i else 0)-lead*b[i])%P for i in range(len(a))]


def finite_orders():
    for m,half in [(3,24),(5,1200)]:
        b=monic_B(m);u=[1]+[0]*(m-2)
        for _ in range(half):
            u=mul_x(u,b)
        assert u==[6]+[0]*(m-2), (m,u)


def unramified(m,d):
    """Res(G_d,H_m) mod 7 via norm of G_d in degree m-1 quotient."""
    assert d%2 and d%7
    if m==1:return 1
    b=monic_B(m);size=m-1
    # At every root of B_m for m<=5, G_d has period 2400:
    # alpha^2400=1 and alpha!=1. For repeated roots (m=4), only
    # evaluations with multiplicity enter the determinant; polynomial
    # residue periodicity is not needed. m=6 has root 1.
    if m==6:
        def g(z):return sum(pow(z,k,7) for k in range(d%6))%7
        return d*g(3)**2*g(5)**2%7
    u=[1]+[0]*(size-1);g=[0]*size
    for _ in range(d%2400):
        g=[(a+c)%7 for a,c in zip(g,u)]
        u=mul_x(u,b)
    cols=[]
    for _ in range(size):
        cols.append(g);g=mul_x(g,b)
    return pow(m,-(d-1),7)*det_mod(list(map(list,zip(*cols))),7)%7


def predict(n):
    assert n>=9 and n%4==1
    e=logp(n);m=n//7**e;a=vp(n);d=n//7**a
    t=0
    if m==6 and a:
        c=logp(d)
        h=harmonic_scaled_fast(d,c+3)
        assert h
        t=e+vp(h)-c-a
        assert t>=0
    V=(7**a-1)*t
    U=unramified(m,d)
    assert U
    return V,U,(a-e*(n-1)+V),(d*U)%7


def verify():
    harmonic_tree();finite_orders()
    # Exhaustive odd residues for all nonsingular bands; distinct from
    # proof via root orders and explicit small-factor factorizations.
    for m in range(1,6):
        for d in range(1,2400,2):
            if d%7:assert unramified(m,d)
    print('harmonic tree: all 7 levels and exceptional odd units passed; order certificates passed')
    full=0
    for n in range(9,150,4):
        V,U,_,_=predict(n)
        r=resultant_quotient(n,n,V+1)
        assert r==7**V*U,(n,V,U,r)
        full+=1
    print('full quotient determinant checks:',full)
    # Target singular sixth band: a=1,2 (including odd square n),
    # exceptional positive harmonic nodes, and controls in other bands.
    cases=[7*43,7*47,49*45,49*2209,7*295,7*299,7*14675,
           7*16731,7*16735,49*337,49*341,49*9,7*11]
    for n in cases:
        assert n%4==1,n
        e=logp(n);a=vp(n);d=n//7**a;m=n//7**e
        V,U,vd,ud=predict(n)
        r=resultant_quotient(n,7**a,V+1)
        assert r==7**V,(n,V,r)
        # Compare the unramified part with the direct product norm modulo 7
        # on G_d, for modest d (A evaluated at d-th roots).
        if d<=300:
            assert resultant_quotient(n,d,1)==U,(n,U)
        if a%2:assert vd%2
        if isqrt(n)**2==n and m==6:assert vd%2==0 and ud in (1,2,4)
    print('ramified quotient determinant checks:',len(cases))
    print('independent unramified checks:',sum(n//7**vp(n)<=300 for n in cases))
    for n in [301,2205,108241,2065]:
        if n%4==1:print('n, v7(D), unit mod7:',n,*predict(n)[2:])


if __name__=='__main__':
    verify()
