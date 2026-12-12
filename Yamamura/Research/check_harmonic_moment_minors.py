"""Replay exact harmonic moment-minor cutoffs and depth hulls."""
import argparse
from functools import lru_cache
from itertools import permutations
from math import gcd, lcm, prod
from sympy import Poly, isprime, primerange, primitive_root, symbols

X = symbols("X")


def poly(row):
    return Poly.from_list(row[::-1], X)


def strip(g, n):
    assert g > 0
    for p in primerange(n + 1):
        while g % p == 0:
            g //= p
    return g


def determinant(rows):
    """Division-free; used with matrices of order at most five."""
    m = len(rows)
    z = 0
    for a in permutations(range(m)):
        parity = sum(a[i] > a[j] for i in range(m) for j in range(i+1,m)) % 2
        z += (-1 if parity else 1) * prod(rows[i][a[i]] for i in range(m))
    return z


def exact_global(s, mmax):
    n = s*s
    L = lcm(*range(1, n+1))
    a = [L] + [L//j for j in range(1,n+1)]
    C = [None] + [poly(a[r::s]) for r in range(1,s)]
    G = poly([1]*s)

    def norm(P):
        z = abs(int(G.resultant(P.rem(G))))
        assert z > 0
        return z

    @lru_cache(None)
    def corr(j):
        return sum(a[i]*a[i+j] for i in range(n+1-j))

    @lru_cache(None)
    def T(j):
        rows = [[] for _ in range(s)]
        for k in range(-n,n+1):
            e, rem = divmod(k-j,s)
            if rem == 0:
                rows[e % s].append(corr(abs(k)))
        return poly([sum(row) for row in rows])

    for m in range(2,mmax+1):
        H = [norm(determinant([[C[r+i+j] for j in range(m)]
                              for i in range(m)])) for r in (1,2)]
        index_sets = [list(range(m)), list(range(m-1))+[m]]
        B = [norm(determinant([[T(j-i) for j in I] for i in I]))
             for I in index_sets]
        print("global",s,m,"ordinary gcd bits",gcd(*H).bit_length(),
              "folded gcd bits",gcd(*B).bit_length(),
              "prime-to-small remainders",strip(gcd(*H),n),strip(gcd(*B),n),flush=True)
        assert strip(gcd(*H),n) == gcd(*B) == 1


def value_depth(a, p, prec):
    k = 0
    a %= p**prec
    if not a:
        return prec
    while a % p == 0:
        a //= p
        k += 1
    return k


def hull(vals):
    points = []
    for i,v in enumerate(vals):
        while len(points) >= 2:
            x,y = points[-2]
            a,b = points[-1]
            if (b-y)*(i-a) < (v-b)*(a-x):
                break
            points.pop()
        points.append((i,v))
    slopes = []
    for (a,b),(i,v) in zip(points,points[1:]):
        assert (v-b) % (i-a) == 0
        slopes.extend([(v-b)//(i-a)]*(i-a))
    return slopes


def joint_formula(a,b,s,d):
    """Recover the joint odd/odd and gap-two count from four margins."""
    E = lambda row: sum(1 if v % 2 == 0 else -1 for v in row)
    S0 = sum(v % 4 == 0 for v in s)
    S2 = sum(v % 4 == 2 for v in s)
    D2 = sum(v % 4 == 2 for v in d)
    out = 4*D2-E(a)-E(b)+2*(S0-S2)
    assert out % 8 == 0
    return out//8


def local(n,M,p,prec,x0,mode="inverse"):
    assert n % M == 0 and isprime(p) and (p-1) % M == 0
    mod = p**prec
    e = 0
    while p**(e+1) <= n:
        e += 1
    g = int(primitive_root(p))
    # Teichmüller lifts, independent of the representative modulo p.
    om = pow(pow(g,(p-1)//M,p),p**(prec-1),mod)
    x = pow(x0,p**(prec-1),mod)
    assert pow(x,n//M,mod) == 1 and pow(om,M,mod) == 1
    y0 = next(y for y in range(1,p) if pow(y,M,p) == x0)
    y0 = pow(y0,p**(prec-1),mod)
    roots = [y0*pow(om,t,mod)%mod for t in range(M)]
    assert len(set(r%p for r in roots)) == M

    # Terms below precision are omitted before reducing to the fibre.
    terms = [(0,p**e)] if e < prec else []
    stride = p**max(0,e-prec+1)
    for j in range(stride,n+1,stride):
        b=j
        v=0
        while b%p==0:
            b//=p
            v+=1
        terms.append((j,p**(e-v)*pow(b,-1,mod) % mod))

    def ev(y):
        return sum(c*pow(y,j,mod) for j,c in terms)%mod

    def reduce(sign):
        out = [0]*M
        for j,c in terms:
            shift,r = divmod(sign*j,M)
            out[r]=(out[r]+c*pow(x,shift,mod))%mod
        return out

    def times(a,b):
        out=[0]*M
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                shift,r=divmod(i+j,M)
                out[r]=(out[r]+u*v*pow(x,shift,mod))%mod
        return out

    ident=[1]+[0]*(M-1)
    a=reduce(1)
    wden = [ev(y) for y in roots]
    beta=0
    if mode == "inverse":
        b=reduce(-1)
        wother = [ev(pow(y,-1,mod)) for y in roots]
    elif mode == "parent-inverse":
        parent=ev(pow(x,-1,mod))
        beta=value_depth(parent,p,prec)
        assert beta < prec
        b=[1]+[0]*(M-1)  # a common unit cannot affect any determinant depth
        wother=[b[0]]*M
    else:
        raise ValueError(mode)

    cancellations=[]

    def channel(P,Q):
        coeff=ident
        for _ in range(P):
            coeff=times(coeff,a)
        for _ in range(Q):
            coeff=times(coeff,b)
        direct = [pow(y,P,mod)*pow(z,Q,mod)%mod for y,z in zip(wden,wother)]

        def mom(r):
            k,j = divmod(r,M)
            value = coeff[j]*pow(x,-k,mod)%mod
            assert value == (sum(w*pow(y,-r,mod) for w,y in zip(direct,roots))
                             *pow(M,-1,mod))%mod
            return value

        expected=sorted(value_depth(w,p,prec) for w in direct)
        assert sum(expected) < prec, "increase precision"
        for shape in ("hankel","toeplitz"):
            vals=[0]
            for m in range(1,M+1):
                mat=[[mom(1+i+j if shape=="hankel" else j-i)
                      for j in range(m)] for i in range(m)]
                vals.append(value_depth(determinant(mat),p,prec))
            assert hull(vals) == expected
            raised=[(m,vals[m],sum(expected[:m])) for m in range(1,M) if vals[m] > sum(expected[:m])]
            if raised:
                cancellations.append((P,Q,shape,raised))
        return [v+Q*beta for v in expected]

    margins=[channel(P,Q) for P,Q in [(1,0),(0,1),(1,1),(1,3)]]
    aa=[value_depth(y,p,prec) for y in wden]
    bb=[value_depth(y,p,prec)+beta for y in wother]
    expect=sum(a%2==1 and b%2==1 and (a-b)%4==2 for a,b in zip(aa,bb))
    assert joint_formula(*margins) == expect
    oo=sum(v%2 for v in margins[0])+sum(v%2 for v in margins[1])-sum(v%2 for v in margins[2])
    assert oo%2==0 and oo//2 == sum(a%2==1 and b%2==1 for a,b in zip(aa,bb))
    gap=sum(v%4==2 for v in margins[3])
    assert gap == sum((a-b)%4==2 for a,b in zip(aa,bb))
    print("local",n,M,p,x0,mode,"paired",list(zip(aa,bb)),"hull spectra",margins,
          "shared-odd/gap-two/joint",(oo//2,gap,expect),"raised minors",cancellations,flush=True)


if __name__ == "__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--sizes", nargs="+", type=int, default=[5,7,21,29])
    args=ap.parse_args()
    for a in range(24):
        for b in range(24):
            assert joint_formula([a],[b],[a+b],[a+3*b]) == int(
                a%2==1 and b%2==1 and (a-b)%4==2)
    # Strict Q3 p>n, a local double contact; then unequal-depth
    # lower-degree control, and nonidentity fibres across the 3/9 bands.
    local(25,5,31,11,1)
    local(13225,5,11,16,1)
    local(3579**2,3,19,4,11)
    local(3579**2,3,19,4,11,"parent-inverse")
    for s in args.sizes:
        exact_global(s,2 if s<7 else 3)
