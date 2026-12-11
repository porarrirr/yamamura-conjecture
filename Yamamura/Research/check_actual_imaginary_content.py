"""Exact actual projected contents; staged integral cyclotomic descent."""
from argparse import ArgumentParser
from math import lcm
from resource import RUSAGE_SELF, getrusage
from time import monotonic

from flint import fmpz_mod_poly_ctx, fmpz_poly, nmod_poly
from sympy import isprime, primitive_root


def q3(n):
    K = n.bit_length()-1
    return 6*(1 << K) <= 4*n < 7*(1 << K)


def residue_set(q):
    return {u*u % q for u in range(1,q)}


def fold(A, d, q, Ctor=fmpz_poly):
    """Reduce degree <2d in the monic cyclotomic quotient, using additive folds."""
    c = A.coeffs()
    c += [0] * (max(d,len(c))-len(c))
    # First reduce X^d=1. Products have degree <2d.
    for j in range(d,len(c)):
        c[j-d] += c[j]
    t = d//q
    lim = d-t
    for j in range(lim,d):
        v = c[j]
        if v:
            for k in range(j%t,lim,t):
                c[k] -= v
    return Ctor(c[:lim])


def sigma(A, u, d, q, Ctor=fmpz_poly):
    c = [0]*d
    for j,a in enumerate(A.coeffs()):
        c[j*u % d] = a
    return fold(Ctor(c),d,q,Ctor)


def mul_fold(A, B, d, q, Ctor):
    """Bound the FLINT packing workspace without changing the arithmetic."""
    if Ctor is not fmpz_poly or d < 3000:
        return fold(A*B,d,q,Ctor)
    av,bv = A.coeffs(),B.coeffs()
    bits = max(c.bit_length() for c in av) + max(c.bit_length() for c in bv) + 32
    chunk = max(256,1_000_000_000//bits)
    if max(len(av),len(bv)) <= chunk:
        return fold(A*B,d,q,Ctor)
    aa = [Ctor(av[j:j+chunk]) for j in range(0,len(av),chunk)]
    bb = [Ctor(bv[j:j+chunk]) for j in range(0,len(bv),chunk)]
    del av,bv
    out = [0]*d
    for i,a in enumerate(aa):
        for j,b in enumerate(bb):
            lo = (i+j)*chunk
            for k,c in enumerate((a*b).coeffs()):
                out[(lo+k)%d] += c
    return fold(Ctor(out),d,q,Ctor)

def orbit_norm(A, gen, order, d, q, Ctor=fmpz_poly):
    """Successive doubling of a consecutive orbit product."""
    if order == 1:
        return A
    k = order//2
    B = orbit_norm(A,gen,k,d,q,Ctor)
    C = mul_fold(B,sigma(B,pow(gen,k,d),d,q,Ctor),d,q,Ctor)
    if order % 2:
        C = mul_fold(C,sigma(A,pow(gen,2*k,d),d,q,Ctor),d,q,Ctor)
    return C


def kernel_descent(A, q, Ctor=fmpz_poly):
    """Compute only the invariant coordinate of the final kernel product."""
    d = q*q
    gen = 1+q
    k = (q-1)//2
    B = orbit_norm(A,gen,k,d,q,Ctor)
    C = mul_fold(B,sigma(A,pow(gen,k,d),d,q,Ctor),d,q,Ctor)
    C = sigma(C,pow(gen,k,d),d,q,Ctor)
    bv,cv = B.coeffs(),C.coeffs()
    small = Ctor([])
    Y = Ctor([0,1])
    for i in range(q):
        v = Ctor(bv[i::q])*Ctor(cv[(-i)%q::q])
        small += v if not i else Y*v
    return fold(small,q,q,Ctor)


def actual(q):
    n = q*q
    L = lcm(*range(1,n+1))
    return [L] + [L//j for j in range(1,n+1)]


def norm_pairs(q, a, compare=False):
    d = q*q
    start = monotonic()
    g = int(primitive_root(d))
    r = (q-1)//2
    low0 = fold(fmpz_poly([sum(a[j] for j in range(i,len(a),q))
                          for i in range(q)]),q,q)
    high0 = fold(fmpz_poly([a[0]+a[-1]]+a[1:-1]),d,q)
    small = kernel_descent(high0,q)
    if compare:
        high1 = orbit_norm(high0,1+q,q,d,q)
        cs = high1.coeffs()
        assert all(not c for i,c in enumerate(cs) if i % q)
        assert small == fmpz_poly(cs[::q])
    assert small.degree() < q-1
    upper = orbit_norm(small,g*g % q,r,q,q)
    lower = orbit_norm(low0,g*g % q,r,q,q)
    if compare:
        direct = orbit_norm(high0,g*g % d,q*r,d,q)
        assert direct == fmpz_poly([int(upper[i//q]) if i % q == 0 else 0
                                   for i in range(q*(q-1))])
    Q, pairs = residue_set(q), []
    assert q-1 not in Q
    for T in (lower,upper):
        A,B = T[0],T[1]
        assert all(T[i] == (B if i in Q else 0) for i in range(1,q-1))
        pairs.append((A,B))
    print("descent",q,round(monotonic()-start,3),getrusage(RUSAGE_SELF).ru_maxrss,
          flush=True)
    return pairs


def mul(q, L, U):
    a,b = L
    c,d = U
    return a*c-(q+1)//4*b*d,a*d+b*c-b*d


def norm(q, t):
    a,b = t
    return a*a-a*b+(q+1)//4*b*b


def modular_verify(q, a, pair, p, d):
    # Use all conjugates literally in the original field, no staging
    # or integer arithmetic. Independent reduction by quotient division.
    x = nmod_poly([0,1],p)
    Phi = (x**d-1)//(x**(d//q)-1)
    A = nmod_poly([int(v % p) for v in a],p) % Phi
    t = nmod_poly([1],p)
    squares = residue_set(q)
    for u in range(1,d):
        if u % q not in squares:
            continue
        c = [0]*d
        for j,v in enumerate(A.coeffs()):
            c[j*u % d] = int(v)
        t = t*nmod_poly(c,p) % Phi
    out = int(pair[0] % p) + int(pair[1] % p)*sum((x**(u*(d//q)) for u in squares),
                                            nmod_poly([],p))
    assert t == out % Phi


def upper_only_mod(q, a, m):
    # This ring can have zero divisors. No coefficient divisions are
    # performed; only the monic additive folds and multiplications.
    C = fmpz_mod_poly_ctx(m)
    d = q*q
    A = fold(C([a[0]+a[-1]]+a[1:-1]),d,q,C)
    B = kernel_descent(A,q,C)
    g = int(primitive_root(q))
    U = orbit_norm(B,g*g % q,(q-1)//2,q,q,C)
    c,e = U[0],U[1]
    return fmpz_poly([int(c),int(e)])[0],fmpz_poly([int(c),int(e)])[1]

def private_part(U,Vmod):
    priv = U
    while True:
        c = priv.gcd(Vmod)
        if c == 1:
            return priv
        priv //= c

def run(q, verify=True):
    assert isprime(q) and q % 4 == 3
    a = actual(q)
    L,U = norm_pairs(q,a,compare=(q<=11))
    T = mul(q,L,U)
    gL,gU = L[0].gcd(L[1]),U[0].gcd(U[1])
    g = T[0].gcd(T[1])
    a0,u0 = tuple(t//gL for t in L),tuple(t//gU for t in U)
    mix = norm(q,a0).gcd(mul(q,a0,u0)[1])
    assert g == gL*gU*mix
    total_lower,total_upper = norm(q,L),norm(q,U)
    private = private_part(total_lower,total_upper % total_lower)
    print("contents",q,"Q3",q3(q*q),gL,gU,g, "mix",mix, "private",private.bit_length(),private.is_square(),
          "sizes",tuple(abs(x).bit_length() for x in T),flush=True)
    assert norm(q,T) == norm(q,L)*norm(q,U)
    if verify and q <= 23:
        res = upper_only_mod(q,a,total_lower)
        assert all((u-v) % total_lower == 0 for u,v in zip(U,res))
        assert private_part(total_lower,norm(q,res) % total_lower) == private
        if gL == 1:
            assert total_lower.gcd(mul(q,L,res)[1]) == total_lower.gcd(g)
    if verify:
        for p in (101,1009,65537):
            for d,t in ((q,L),(q*q,U)):
                modular_verify(q,a,t,p,d)
    if q in (7,11,23,47,79):
        assert (gL,gU,mix,g) == (1,1,1,1)
        assert not private.is_square()
    return g, L, U, T

def q79_private_lift():
    q,p,x = 79,317,218
    n,m = q*q,p*p
    assert q3(n) and isprime(p) and pow(x,q,p) == 1 and x != 1
    assert p % q == 1 and p % (q*q) != 1
    z = nmod_poly([0,1],p)
    h = nmod_poly([0]+[pow(j,-1,p) for j in range(1,n//p+1)],p)
    assert (pow(z,n,h)-1).gcd(h) == z-x
    w = pow(x,p,m)
    assert (w,pow(w,q,m)) == (4973,1)
    # Independently group the p-divisible coefficients and the unit
    # denominators before adding their normalized value modulo p².
    high = sum(pow(w,j*p,m)*pow(j,-1,m) for j in range(1,n//p+1)) % m
    low = (1+sum(pow(x,j,p)*pow(j,-1,p) for j in range(1,n+1) if j % p)) % p
    v = (high+p*low) % m
    assert v == p*296
    print("q79 private lift",w,high,low,v,flush=True)


def fully_split_private_lifts():
    rows = [
        (79,137303,66228,10368227667,122963),
        (167,278891,157808,43915450232,45711),
    ]
    for q,p,x,w,digit in rows:
        n,m = q*q,p*p
        assert q3(n) and isprime(p) and (p-1) % n == 0
        z = nmod_poly([0,1],p)
        h = nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
        D = (z**n-1).gcd(h)
        if h(1) == 0:
            D //= z-1
        assert D == z-x
        assert pow(x,p,m) == w and pow(w,n,m) == 1 and pow(w,q,m) != 1
        # Direct and independently lifted inverses give the same digit.
        v, v2, power = 1, 1, 1
        for j in range(1,n+1):
            power = power*w % m
            inv = pow(j,-1,p)
            inv2 = inv - p*((j*inv-1)//p*inv % p)
            v = (v + power*pow(j,-1,m)) % m
            v2 = (v2 + power*inv2) % m
        assert v == v2 == p*digit and 0 < digit < p
        print("upper private lift",q,p,x,w,digit,flush=True)


def shifted_opposite_control():
    # This is a different polynomial, explicitly not the Yamamura input.
    q,p,t = 79,37447,568057
    n,m = q*q,p*p
    assert q3(n) and isprime(p) and p == 6*n+1 and t % 24 == 1
    assert pow(q,(p-1)//2,p) == p-1
    z = nmod_poly([0,1],p)
    S = (z**n-1)//(z-1)
    H = nmod_poly([t%p]+[pow(j,-1,p) for j in range(1,n+1)],p)
    actual = H-(t%p-1)
    assert S.gcd(actual) == 1
    actual_unit = int(S.resultant(actual))
    assert actual_unit == 15325 and pow(actual_unit,(p-1)//2,p) == p-1
    D = S.gcd(H)
    xs = (27003,9496)
    assert D == (z-xs[0])*(z-xs[1])
    G = 729
    assert pow(G,n,p) == 1 and pow(G,q,p) != 1
    digits = []
    for j,x in zip((25,453),xs):
        assert pow(G,j,p) == x and j % q != 0
        assert pow(j%q,(q-1)//2,q) == (1 if j == 25 else q-1)
        w = pow(x,p,m)
        assert pow(w,n,m) == 1 and pow(w,q,m) != 1
        v = (t+sum(pow(w,i,m)*pow(i,-1,m) for i in range(1,n+1))) % m
        assert v % p == 0 and v != 0
        digits.append(v//p)
    regular = int((S//D).resultant(H))
    assert digits == [21462,14890] and regular == 28664
    assert pow(regular*digits[0]*digits[1] % p,(p-1)//2,p) == 1
    print("shifted opposite control",p,t,xs,digits,regular,"actual nonsquare unit",actual_unit,flush=True)


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("q", nargs="*", type=int, default=[7,11,23])
    p.add_argument("--no-modular", action="store_true")
    args = p.parse_args()
    fully_split_private_lifts()
    shifted_opposite_control()
    for q in args.q:
        run(q,verify=not args.no_modular)
        if q == 79:
            q79_private_lift()
