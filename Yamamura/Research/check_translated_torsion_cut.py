"""Exact signed residual and proper finite-log packet cuts; no degree sweep."""
import argparse
import platform
import resource
import time
from functools import lru_cache
from math import gcd, lcm

import sympy as sp

X = sp.Symbol("X")
Z = sp.Poly(X, X)
Y = 1 - Z
CEN = 2*Z-1


@lru_cache(None)
def trace(e):
    a, b = sp.Poly(2, X), sp.Poly(1, X)
    for _ in range(e):
        a, b = b, b-Z*a
    return a


def diag(e, sign):
    P = (trace(e)-1).exquo(Z) if sign == 1 else trace(e)-Z**e
    c, fs = P.factor_list()
    c = abs(int(c))
    ds = 0
    for f, _ in fs:
        if f == Z-1:
            continue
        d = f.degree()
        ds += d
        v = f if sign == 1 else sp.Poly.from_list(f.all_coeffs()[::-1], X)
        a = abs(int(f.resultant(v.compose(Z**e))))
        assert a
        c *= a
    assert c and c.bit_length() <= ds**2+((e+1)*ds+1)*(e+2)+1
    return c


def mixed_raw(a,b):
    assert abs(a)>=2 and abs(b)>=2
    u,v=max(0,-a),max(0,-b)
    return Z**(a+u)*Y**v + Z**u*Y**(b+v) - Z**u*Y**v


def mixed_diag(a,b):
    P=mixed_raw(a,b)
    c,fs=P.factor_list()
    c=abs(int(c))
    dsum=0
    for f,_ in fs:
        if f in (Z,Z-1,Z**2-Z+1):
            continue
        dsum += f.degree()
        w=f if a>0 else sp.Poly.from_list(f.all_coeffs()[::-1],X)
        d=abs(int(f.resultant(w.compose(Z**abs(a)))))
        assert d
        c *= d
    assert c and c.bit_length() <= dsum**2+((abs(a)+1)*dsum+1)*(abs(b)+2)+1
    return c


@lru_cache(None)
def tails(g):
    L = lcm(*range(1, g))
    T = sp.Poly.from_list([L//j for j in range(1, g)]+[0], X)
    H = sp.Poly.from_list([L//j for j in range(g-1, 0, -1)]+[0], X)
    R = (Z**g+Y**g-1).exquo(Z*Y)
    AA = (T-T.compose(Y)).exquo(CEN)
    AB = L*(1+Y**g)+T+H.compose(Y)
    BB = (L*(Z**g-Y**g)+H-H.compose(Y)).exquo(CEN)
    return L, T, H, R, (AA, AB, BB)


def powrem(b, k, mod):
    ans = sp.Poly(1, X, domain=mod.domain).rem(mod, auto=False)
    b = b.rem(mod, auto=False)
    while k:
        if k & 1:
            ans = (ans*b).rem(mod, auto=False)
        b = (b*b).rem(mod, auto=False)
        k >>= 1
    return ans


def lift_log(p, mod):
    """Evaluate the full finite logarithm in a small quotient via p^2."""
    q = p*p
    u = sp.Poly.from_list([int(c) for c in mod.monic().all_coeffs()], X, modulus=q)
    x = Z.set_modulus(q)
    num = 1-powrem(x,p,u)-powrem(1-x,p,u)
    vals = [int(c) for c in num.all_coeffs()]
    assert all(v%p == 0 for v in vals)
    return sp.Poly.from_list([v//p for v in vals], X, modulus=p)


def no_center(h):
    z = CEN.set_modulus(h.get_modulus())
    while h.degree() >= 1 and h.rem(z).is_zero:
        h = h.exquo(z)
    return h.monic()


def torsion(p, n, mod):
    mod = mod.monic()
    for z in (Z, Y):
        mod = mod.gcd(powrem(z.set_modulus(p),n,mod)-1)
    return no_center(mod)


def packets(p,g,mod):
    L,T,H,_,_ = tails(g)
    x = Z.set_modulus(p)
    y = 1-x
    lf = lift_log(p,mod)
    ti = T.set_modulus(p).mul_ground(pow(L,-1,p))
    hi = H.set_modulus(p).mul_ground(pow(L,-1,p))
    xp = powrem(x,g,mod)
    yp = powrem(y,g,mod)
    return ((1+lf+ti).rem(mod, auto=False), (1+lf+ti.compose(y)).rem(mod, auto=False),
            (xp-lf+hi).rem(mod, auto=False), (yp-lf+hi.compose(y)).rem(mod, auto=False))


def stationary(p,g,j):
    L,T,H,R,B = tails(g)
    mod = torsion(p,p-g,R.set_modulus(p).gcd(B[j].set_modulus(p)))
    if mod.degree() <= 0:
        return mod, False
    a, b, c, d = packets(p,g,mod)
    i, k = ((a,b),(a,d),(c,d))[j]
    return mod.gcd(i).gcd(k), True


def small_divisors(v):
    """Full deterministic trial-division with a documented size cap."""
    assert 0 < v <= 10**12, v
    d = 2
    while d*d <= v:
        if v%d == 0:
            yield d
            while v%d == 0:
                v //= d
        d = 3 if d == 2 else d+2
    if v > 1:
        yield v


def certificates(max_gap):
    prime_rows = lifted = 0
    collisions = []
    reports = []
    for g in range(2,max_gap+1,2):
        L,T,H,R,B = tails(g)
        torsion_cert = diag(g,1)
        for j,b in enumerate(B):
            d = abs(int(R.resultant(b)))
            assert d
            common = gcd(torsion_cert,d)
            # Strip small primes first so the exact trial-division cap only
            # measures the remaining candidate-prime contribution.
            for p in sp.primerange(2,g+1):
                while common%p == 0:
                    common //= p
            for p in small_divisors(common):
                n = p-g
                if n<=1 or n%2 == 0:
                    continue
                assert p>g
                h, evaluated = stationary(p,g,j)
                reports.append((g,p,j,h.degree()))
                prime_rows += 1
                lifted += evaluated
                if h.degree()>0:
                    collisions.append((g,p,j,str(h.as_expr())))
        if g & (g-1) == 0 and g>=4:
            # Check the square-cut proof's mod-2 reductions on representatives.
            assert all(int(c)%2==0 for c in R.all_coeffs())
            assert [b.set_modulus(2).as_expr() for b in B] == [1,1,1]
    print("gap rows",prime_rows,"p^2 finite log lifts",lifted,"candidates",reports,flush=True)
    print("proper stationary collisions",collisions,flush=True)
    return collisions


def direct_controls():
    comparisons = pairs = exts = 0
    seen = False
    for p in list(sp.primerange(5,140)):
        x = Z.set_modulus(p)
        y = 1-x
        for g in range(2,min(26,p-2)+1,2):
            n = p-g
            f = sp.Poly.from_list([pow(j,-1,p) for j in range(n,0,-1)]+[1],X,modulus=p)
            rev = sp.Poly.from_list(f.all_coeffs()[::-1],X,modulus=p)
            _,_,_,R,B = tails(g)
            mod = torsion(p,n,R.set_modulus(p))
            if mod.degree() <= 0:
                continue
            seen |= (n,p)==(21,43)
            a,b,c,d = packets(p,g,mod)
            assert (a-f).rem(mod, auto=False).is_zero and (b-f.compose(y)).rem(mod, auto=False).is_zero
            assert (c-powrem(x,g,mod)*rev).rem(mod, auto=False).is_zero
            assert (d-powrem(y,g,mod)*rev.compose(y)).rem(mod, auto=False).is_zero
            for j,(i,k) in enumerate([(a,b),(a,d),(c,d)]):
                exact = mod.gcd(i).gcd(k)
                assert exact == stationary(p,g,j)[0]
                comparisons += 1
            on_fp = sum(mod.eval(a)==0 for a in range(p))
            pairs += on_fp
            exts += mod.degree()-on_fp
    assert seen and comparisons and pairs and exts
    # Signed CRT certs checked on split torsion, in both directions.
    counts = [0,0]
    for e in range(2,15):
        for sign in (1,-1):
            a = diag(e,sign)
            for p in sp.primerange(3,151):
                for n in range(3,65,2):
                    if (p-sign*e)%n:
                        continue
                    for x in range(2,p):
                        if pow(x,n,p)==pow((1-x)%p,n,p)==1:
                            assert a%p==0
                            counts[sign==-1] += 1
    assert all(counts)
    print("dense packet comparisons",comparisons,"split/extension torsion points",pairs,exts,
          "signed split controls",counts,flush=True)


def mixed_and_collision_controls():
    # Mixed small signed certificates and a real translated pair in F_11.
    certs = [(a,b,mixed_diag(a,b)) for a in (-5,-4,-3,-2,2,3,4,5)
             for b in (-6,-4,-2,2,3,5,6)]
    assert mixed_diag(-4,6)%11==0
    mixed_matches=0
    for a,b,c in certs:
        for p in sp.primerange(3,62):
            for x in range(2,p):
                y=(1-x)%p
                if x==y or pow(x,(p-1)//((p-1)&-(p-1)),p)!=1 or \
                        pow(y,(p-1)//((p-1)&-(p-1)),p)!=1:
                    continue
                if pow(x,a,p)==x and pow(y,b,p)==y:
                    assert c%p==0
                    mixed_matches += 1
    # Distinct orders in F_(37^2): x=16+7√2, y=22−7√2, returns (−20,37).
    f=sp.Poly(X**2-32*X+10,X,modulus=37)
    assert f.is_irreducible
    x=Z.set_modulus(37)
    y=1-x
    assert powrem(x,57,f).is_one and all(not powrem(x,j,f).is_one for j in (3,19))
    assert powrem(y,171,f).is_one and all(not powrem(y,j,f).is_one for j in (9,57))
    raw=mixed_raw(-20,37).set_modulus(37)
    assert raw.rem(f).is_zero and raw.compose(powrem(x,37,f)).rem(f).is_zero

    # A finite-log cross edge may genuinely cancel beyond the gap band.
    p,n=919,459
    assert list(small_divisors(p)) == [p]
    assert pow(64,119,127)==1 and (1-64)%127==64
    vals=[]
    for x in range(2,p):
        if pow(x,n,p)!=1:
            continue
        v, u = 1,1
        for j in range(1,n+1):
            u=u*x%p
            v=(v+u*pow(j,-1,p))%p
        if v==0:
            q=p*p
            lift=pow(x,p,q)
            assert pow(lift,n,q)==1
            f=(1+sum(pow(lift,j,q)*pow(j,-1,q) for j in range(1,n+1)))%q
            assert f and f%p==0
            order=next(int(d) for d in sp.divisors(n) if pow(x,int(d),p)==1)
            vals.append((x,order,f//p))
    assert vals==[(462,459,535),(612,153,413)]
    assert pow((1-462)%p,-1,p)==612 and pow(462,-1,p)!=612
    print("mixed certificates",len(certs),"matched controls",mixed_matches,
          "outside-range two odd rows",vals,flush=True)


if __name__ == "__main__":
    t = time.monotonic()
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-gap", type=int, default=64, choices=range(2,65,2))
    args = parser.parse_args()
    print("Python",platform.python_version(),"SymPy",sp.__version__,flush=True)
    direct_controls()
    mixed_and_collision_controls()
    collisions = certificates(args.max_gap)
    assert not collisions
    print("elapsed",round(time.monotonic()-t,2),"RSS KiB",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
