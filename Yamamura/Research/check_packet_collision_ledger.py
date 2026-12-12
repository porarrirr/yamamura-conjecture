#!/usr/bin/env python3
"""Exact collision incidence and compressed singleton signs, without full stationary jets."""
import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from math import lcm, prod
from pathlib import Path
from random import Random
from time import monotonic

from flint import fmpz, fmpz_poly
from sympy import Poly, cyclotomic_poly, divisors

N = 231**2
DEPENDENCY = "3aeb4b281f2195439d982e22b2e7f333afeb312ea118f28ef8ff38ecaef9ed30"


def helper(path):
    assert sha256(path.read_bytes()).hexdigest() == DEPENDENCY
    spec = spec_from_file_location("pinned_tensor", path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def rows(n, through):
    return [int(d) for d in divisors(n) if 1 < d <= through]


def product_tree(z):
    tree = [list(z)]
    assert tree[0]
    while len(tree[-1]) > 1:
        r = tree[-1]
        tree.append([r[i] * r[i + 1] if i + 1 < len(r) else r[i]
                     for i in range(0, len(r), 2)])
    return tree


def cross_gcds(ws):
    tree = product_tree(ws)
    rem = tree[-1]
    for level in reversed(tree[:-1]):
        rem = [rem[i // 2] % (x*x) for i, x in enumerate(level)]
    out = []
    for w, r in zip(ws, rem, strict=True):
        q, t = divmod(r, w)
        assert not t
        out.append(w.gcd(q))
    return out


def full_part(w, carrier):
    """Largest divisor of positive w supported on carrier."""
    x = w.gcd(carrier)
    while (y := w.gcd(x*x)) != x:
        x = y
    return x


def incidence(n, row):
    w = [fmpz(abs(r[0])) for r in row]
    d = [full_part(x, 2*n) for x in w]
    m = [x//y for x, y in zip(w, d, strict=True)]
    internal = [x.gcd(r[1]) for x, r in zip(m, row, strict=True)]
    cross = cross_gcds(m)
    c = [full_part(x, u*v) for x, u, v in zip(m, internal, cross, strict=True)]
    s = [x//y for x, y in zip(m, c, strict=True)]
    return d, m, internal, cross, c, s


def jac(a, b):
    return int(fmpz(a).jacobi(b))


def symbols(row, d, c, s):
    """For actual full packets, returns two singleton products and their ratio.

    On a proper subset it computes the two jet characters for the partial
    product only, not the actual polynomial's complete Hasse products.
    """
    k = sum(x % 4 == 3 for x in s)
    common = (-1)**(k*(k-1)//2)
    v = [x*y for x, y in zip(d, c, strict=True)]
    # V is supported only at collision, dyadic and degree primes.
    # Delete each own symbol by multiplying by it again.
    c_all, d_all = prod(c), prod(d)
    numerator = d_all if c_all.is_square() else c_all*d_all
    levels = product_tree(s)
    rem = [numerator % levels[-1][0]]
    for level in reversed(levels[:-1]):
        rem = [rem[i // 2] % x for i, x in enumerate(level)]
    common *= prod(jac(r, x)*jac(y, x)
                   for r,y,x in zip(rem,v,s,strict=True))
    a, b = (prod(jac(r[t], x) for r, x in zip(row, s, strict=True))
            for t in (1, 2))
    assert common in (-1, 1) and a in (-1, 1) and b in (-1, 1)
    return common*a, common*b, a*b


def controls(mod):
    rng = Random(20261212)
    for _ in range(240):
        w = [fmpz(prod(p**rng.randrange(4) for p in (3, 5, 7, 11, 13, 17)))
             for _ in range(rng.randrange(1, 12))]
        assert cross_gcds(w) == [x.gcd(prod(w[:i]+w[i+1:])) for i, x in enumerate(w)]
        row = []
        # Two arbitrary jets with identical zero pattern, as for a twist
        # nonzero on all roots; the numerator need not have shared sign.
        for x in w:
            j = rng.randrange(1, 230)
            row.append((x, j, j**3))
        check_symbols(1, row)
    for n in (9, 25, 49, 81, 225):
        L = lcm(*range(1, n+1))
        row = [mod.norm(e, (mod.harmonic(n, e, L), fmpz_poly([1]), fmpz_poly([1, -1])))
               for e in rows(n, n)]
        for e, val in zip(rows(n, n), row, strict=True):
            mod.modular_packet_controls(n, e, val, L)
        if n in (9,25):
            from tempfile import TemporaryDirectory
            with TemporaryDirectory() as tmp:
                p = Path(tmp)/"relative.tensor"
                for e, r in zip(rows(n,n), row, strict=True):
                    p.unlink(missing_ok=True)
                    assert checkpointed_packet(mod,n,e,L,p) == r[:2]
                    assert checkpointed_packet(mod,n,e,L,p) == r[:2]
        a, b, ratio = check_symbols(n, row)
        _, _, _, _, _, singles = incidence(n, row)
        root_symbols = []
        for e, r, x in zip(rows(n,n), row, singles, strict=True):
            if x == 1:
                continue
            modulus = int(x)
            z = int(r[1]-r[2])*pow(int(r[1]), -1, modulus) % modulus
            assert mod_horner(reversed(mod.harmonic(n,e,L).coeffs()), z, modulus) == 0
            assert mod_horner(Poly(cyclotomic_poly(e)).all_coeffs(), z, modulus) == 0
            root_symbols.append(jac(1-z,x))
        assert prod(root_symbols) == ratio
        print("complete actual n", n, "singleton symbols", (a, b), "ratio", ratio, flush=True)
        if n == 25:
            assert (a, b) == (-1, -1)
            d, _, _, _, c, u = incidence(n, row)
            assert prod(c) == 31**2
            angular = prod((x*y) % 31 for x,y in zip(d,u,strict=True)) % 31
            assert angular == 15 and jac(angular, 31) == -1
    print("240 exact batch and reciprocity controls; five complete harmonic controls", flush=True)


def mod_horner(coefficients, z, modulus):
    value = 0
    for c in coefficients:
        value = (value*z+int(c)) % modulus
    return value


def check_symbols(n, row):
    d, m, inner, cross, c, s = incidence(n, row)
    w = [fmpz(r[0]) for r in row]
    prod_w = prod(w)
    global_jets = [sum(fmpz(r[t])*(prod_w//x) for x, r in zip(w, row, strict=True))
                   for t in (1, 2)]
    assert prod(c) == full_part(prod(m), prod(m).gcd(global_jets[0]))
    a, b, ratio = symbols(row, d, c, s)
    assert (a,b) == tuple(jac(J, prod(s)) for J in global_jets)
    assert a*b == ratio
    return a,b,ratio


def checkpointed_packet(mod, n, e, L, p, ascending=False):
    if p.exists():
        d, values = mod.read_record(p)
        assert d >= 1 and e % d == 0 and len(values) == 2
    elif e % 9 == 0:
        d = e//3
        values = mod.wild_cubic(mod.tensor(d), *mod.harmonic_sections(n, e, 3))
        mod.write_record(p, d, values)
    else:
        d = e
        values = (mod.tensor(d).reduce(mod.harmonic(n, d, L)), fmpz_poly([1]))
        mod.write_record(p, d, values)
    if not ascending:
        return mod.resume_norm(d, values, p)
    t = monotonic()
    while d > 1:
        ring = mod.tensor(d)
        q = min(ring.factors)
        values = ring.descend(values, q)
        d //= q
        mod.write_record(p, d, values)
        print("ascending relative step", q, d, round(monotonic()-t, 3), flush=True)
    assert all(f.degree()<=0 for f in values)
    return tuple(f[0] for f in values)


def exact_cut(mod, store, through, replay, pairwise, seal_through, checkpoints, extension_only, ascending, extension_packets=None):
    L = lcm(*range(1, N+1))
    ds = rows(N, through)
    if extension_packets is not None:
        assert extension_only and seal_through is not None
        assert len(extension_packets) == len(set(extension_packets))
        assert all(e in ds and e > seal_through for e in extension_packets)
        ds = rows(N, seal_through) + extension_packets
    store.mkdir(parents=True, exist_ok=True)
    row = []
    for e in ds:
        t = monotonic()
        p = store/f"packet-{e}.tensor"
        if replay and not p.exists():
            if checkpoints is not None:
                checkpoints.mkdir(parents=True, exist_ok=True)
                val = checkpointed_packet(mod, N, e, L, checkpoints/f"relative-{N}-{e}.tensor", ascending)
            else:
                val = mod.norm(e, (mod.harmonic(N, e, L), fmpz_poly([1])), trace=True)
            assert mod.modular_packet_controls(N, e, val, L) >= 2
            mod.write_record(p, e, tuple(fmpz_poly([x]) for x in val))
        d, polys = mod.read_record(p)
        assert d == e and len(polys) >= 2 and all(f.degree() <= 0 for f in polys)
        vals = tuple(f[0] for f in polys[:2])
        assert vals[0] > 0
        assert mod.modular_packet_controls(N, e, vals, L) >= 2
        row.append(vals)
        print(e, [(x.bit_length(), mod.digest(x)) for x in vals], round(monotonic()-t, 3), flush=True)
    if extension_only:
        assert seal_through in (847, 1617, 2541, 4851) and through > seal_through
        assert not pairwise
        m = [w//full_part(w, 2*N) for w, _ in row]
        print("assumed exact prefix through", seal_through, flush=True)
    else:
        t = monotonic()
        _, m, internal, cross, _, _ = incidence(N, row)
        print("batch incidence seconds", round(monotonic()-t, 3), flush=True)
        assert all(g == 1 for g in internal), list(zip(ds, internal))
        assert [(e, int(g)) for e, g in zip(ds, cross, strict=True)
                if g != 1] == [(7, 43), (21, 43)]
    if seal_through:
        t = monotonic()
        prefix = prod(x for e,x in zip(ds,m,strict=True) if e <= seal_through)
        for e,x,(_,jet) in zip(ds,m,row,strict=True):
            if e > seal_through:
                # A single GCD tests the union of the internal and cross
                # prime supports. Split the two carriers only on failure.
                if extension_only:
                    g = x.gcd((jet % x) * (prefix % x) % x)
                    if g != 1:
                        raise ArithmeticError((e, x.gcd(jet), x.gcd(prefix)))
                    print("extension internal/cross gcd", e, "1", flush=True)
                else:
                    g = x.gcd(prefix)
                    assert g == 1, (e,g)
                    print("extension cross gcd", e, "1", flush=True)
                prefix *= x
        print("extension seconds", round(monotonic()-t, 3), flush=True)
    if pairwise:
        t = monotonic()
        exact = [(ds[i], ds[j], int(g)) for i,j in combinations(range(len(m)), 2)
                 if (g := m[i].gcd(m[j])) != 1]
        assert exact == [(7,21,43)]
        print("direct pairwise seconds", round(monotonic()-t, 3), flush=True)
    missing = sorted(set(rows(N,N))-set(ds))
    print("conditionally extended packets" if extension_only else "completed packets", len(ds), "tame collision support {43} on checked packets",
          "missing packets", missing, flush=True)


def validate_relative(n,d,e,expected,prime=998244353):
    from flint import nmod_poly as P
    from math import gcd
    p=prime; assert p>n and e>0 and d%e==0
    r=d//e
    ds=list(map(int,divisors(d)))
    x=P([0,1],p); C={}
    for f in ds:
        z=x**f-1
        for j in ds:
            if j>=f:break
            if f%j==0:z,rem=divmod(z,C[j]); assert not rem
        C[f]=z
    M=C[d]
    # Cancel global denominator in the input and restore it via modular scaling.
    from math import lcm
    L=lcm(*range(1,n+1))%p
    a=[0]*d; a[0]=L; inv=[0,1]+[0]*(n-1)
    for i in range(1,n+1):
        if i>1:inv[i]=-(p//i)*inv[p%i]%p
        a[i%d]=(a[i%d]+L*inv[i])%p
    V=P([1],p); J=P([0],p); group=0
    for u in range(1,d+1,e):
        if gcd(u,d)!=1:continue
        group+=1
        w=[0]*d
        for i,c in enumerate(a):w[i*u%d]=c
        w=P(w,p)%M
        V,J=(V*w)%M, (J*w+V)%M
    assert group*C[e].degree()==M.degree()
    for polynomial,w in zip(expected,(V,J),strict=True):
        target=[0]*d
        for i,c in enumerate(polynomial):target[i*r%d]=(target[i*r%d]+int(c%p))%p
        assert P(target,p)%M==w, (n,d,e,p)
    return group

if __name__ == "__main__":
    p = argparse.ArgumentParser(__doc__)
    p.add_argument("dependency", type=Path)
    p.add_argument("--records", type=Path)
    p.add_argument("--checkpoints", type=Path, help="atomic relative checkpoints for --replay")
    p.add_argument("--ascending", action="store_true", help="in checkpointed replay, descend the smallest prime first")
    p.add_argument("--through", type=int, default=1089)
    p.add_argument("--replay", action="store_true", help="compute missing packet records")
    p.add_argument("--pairwise", action="store_true")
    p.add_argument("--seal-through", type=int, help="also check extension gcds against prefix products")
    p.add_argument("--extension-packets", nargs="+", type=int,
                   help="check only these distinct packets above the sealed prefix, in this order")
    p.add_argument("--extension-only", action="store_true", help="trust the named prefix proof and recheck added packets only")
    p.add_argument("--validate-relative", nargs=2, metavar=("CONDUCTOR", "RECORD"),
                   help="check a partial norm and jet via independent finite-field orbit products")
    opt = p.parse_args()
    mod = helper(opt.dependency)
    controls(mod)
    if opt.validate_relative:
        conductor, record = opt.validate_relative
        e, polys = mod.read_record(Path(record))
        for prime in (998244353, 1000000007, 1000000009):
            group = validate_relative(N, int(conductor), e, polys, prime)
            print("relative controls", conductor, e, prime, "orbit size", group, flush=True)
    if opt.records:
        exact_cut(mod, opt.records, opt.through, opt.replay, opt.pairwise, opt.seal_through,
                  opt.checkpoints, opt.extension_only, opt.ascending, opt.extension_packets)
