"""Exact local replay for parent Newton polygons and trace-form signs.

The fast summary uses only relative packet coefficients and the parent residue
degree. The independent comparison builds each prime-field trace Gram and
evaluates every Hilbert-symbol pair. No floating point is used.
"""
from functools import cache
from math import isqrt, lcm
from random import Random
from sympy import Poly, Symbol, isprime, n_order, primerange

X = Symbol("X")


class Ring:
    def __init__(self, p, e, precision):
        self.p, self.e, self.precision = p, e, precision
        self.mod = p**precision
        self.zero, self.one = (0,)*e, (1,)+(0,)*(e-1)
        rng = Random(100*p+e)
        if e == 1:
            self.h = (0,)
        else:
            while True:
                h = tuple(rng.randrange(p) for _ in range(e))
                if Poly(X**e+sum(h[i]*X**i for i in range(e)), X, modulus=p).is_irreducible:
                    self.h = h
                    break

    def at(self, x):
        return (x % self.mod,) + self.zero[1:]

    def add(self, a, b):
        return tuple((x+y) % self.mod for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple((x-y) % self.mod for x, y in zip(a, b))

    def mul(self, a, b):
        e, M = self.e, self.mod
        t = [0]*(2*e-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                t[i+j] += x*y
        for i in range(2*e-2, e-1, -1):
            u = t[i] % M
            for j, h in enumerate(self.h):
                t[i-e+j] -= u*h
        return tuple(x % M for x in t[:e])

    def power(self, a, k):
        b = self.one
        while k:
            if k & 1:
                b = self.mul(b, a)
            a = self.mul(a, a)
            k //= 2
        return b

    def value(self, a):
        if a == self.zero:
            return self.precision
        z, j = self.p, 0
        while all(x % z == 0 for x in a):
            z *= self.p
            j += 1
        return j

    def reduce(self, a, d=0):
        D = self.p**d
        assert all(x % D == 0 for x in a)
        return tuple(x//D % self.p for x in a)

    def root(self, n, q):
        assert (self.p**self.e-1) % n == 0
        rng = Random(202606+n+self.p)
        H = self.p**(self.precision-1)
        k = H*pow(H, -1, n)
        for _ in range(500):
            a = tuple(rng.randrange(self.p) for i in range(self.e))
            if a == self.zero:
                continue
            z = self.power(self.power(a, (self.p**self.e-1)//n), k)
            assert self.power(z, n) == self.one
            if self.power(z, n//q) != self.one:
                return z
        raise AssertionError("no primitive root found")


def packet(R, values):
    row = [R.one]
    for a in values:
        nxt = [R.zero]*(len(row)+1)
        for i, b in enumerate(row):
            nxt[i] = R.add(nxt[i], R.mul(a, b))
            nxt[i+1] = R.add(nxt[i+1], b)
        row = nxt
    return row[::-1]  # entry k = coefficient of T^(m-k)


def vertices(R, row):
    assert R.value(row[-1]) < R.precision, "precision below packet norm depth"
    V = []
    for j, a in enumerate(row):
        v = R.value(a)
        if v == R.precision:
            continue
        while len(V) >= 2:
            i0, v0 = V[-2]
            i1, v1 = V[-1]
            if (v1-v0)*(j-i1) < (v-v1)*(i1-i0):
                break
            V.pop()
        V.append((j,v))
    assert V[0] == (0,0) and V[-1][0] == len(row)-1
    return V


def parent_summary(R, S, f, a, b, check_twist=True):
    """Return per-depth multiplicities and two normalized unit characters."""
    va = vertices(R, a)
    if check_twist:
        assert va == vertices(R, b)
    assert all(R.value(b[j])==v for j,v in va)
    def mark(x):
        z = S.power(x, (R.p**f-1)//2)
        assert z in (S.one, S.at(-1))
        return 1 if z == S.one else -1
    out, u0, u1 = [], 1, 1
    for (i, vi), (j, vj) in zip(va, va[1:]):
        m = j-i
        d, rem = divmod(vj-vi, m)
        assert not rem
        y0, y1 = mark(R.reduce(a[j], vj)), mark(R.reduce(b[j], vj))
        D = (-1)**((f-1)*m)
        out.append((d, f*m, D*y0*u0, D*y1*u1))
        u0, u1 = y0, y1
    return out


def leg(a, p):
    x = pow(a % p, (p-1)//2, p)
    assert x
    return -1 if x == p-1 else 1


def signature(parts, w, p):
    depth, count, odd, even = 0, 0, 1, 1
    for d, m, a, b in parts:
        depth += d*m
        u = (a,b)[w]
        if d % 2:
            count += m
            odd *= u
        else:
            even *= u
    return depth, odd*even, leg(-1,p)**(count*(count-1)//2)*(even if count%2 else odd)


def orbits(ids, p, n):
    pending = set(ids)
    while pending:
        i = min(pending)
        A, j = [], i
        while j in pending:
            pending.remove(j)
            A.append(j)
            j = (j*p) % n
        assert j == i
        yield A


def pivots(A, p):
    """Independent diagonalization of a nonsingular residue trace Gram."""
    A = [r[:] for r in A]
    out = []
    while A:
        n = len(A)
        j = next((j for j in range(n) if A[j][j]), None)
        if j is None:
            i, j = next((i,j) for i in range(n) for j in range(i+1,n) if A[i][j])
            for t in range(n):
                A[i][t] = (A[i][t]+A[j][t]) % p
            for t in range(n):
                A[t][i] = (A[t][i]+A[t][j]) % p
            j = i
        A[0], A[j] = A[j], A[0]
        for row in A:
            row[0], row[j] = row[j], row[0]
        a = A[0][0]
        assert a
        out.append(a)
        ia = pow(a,-1,p)
        A = [[(A[i][j]-A[i][0]*A[0][j]*ia)%p for j in range(1,n)]
             for i in range(1,n)]
    return out


def full_signature(R, S, Z, A, p):
    n = len(Z)
    D = []
    for O in orbits(range(1,n),p,n):
        i, g = O[0], len(O)
        d = R.value(A[i])
        assert d < R.precision and all(R.value(A[j])==d for j in O)
        x, u = R.reduce(Z[i]), R.reduce(A[i],d)
        tr = []
        for _ in range(2*g-1):
            r, t = S.zero, u
            for j in range(g):
                r = S.add(r,t)
                t = S.power(t,p)
            assert not any(r[1:])
            tr.append(r[0])
            u = S.mul(u,x)
        D += [(d,leg(a,p)) for a in pivots([[tr[a+b] for b in range(g)]
                                            for a in range(g)],p)]
    depth, unit, H = sum(d for d,u in D), 1, 1
    for i,(a,u) in enumerate(D):
        unit *= u
        for b,v in D[:i]:
            H *= leg(-1,p)**(a*b)*u**b*v**a
    return depth,unit,H


@cache
def harmonic(q):
    n = q*q
    L = lcm(*range(1,n+1))
    return [L]+[L//i for i in range(1,n+1)]


def relative_cyclotomic_jets(q, coeff, mod, m):
    """Coefficient circuit over Z/mod in the power basis of Phi_(q^2).
    No upper roots or splitting field are used. Return first m+1 T rows.
    """
    n, deg = q*q, q*(q-1)
    zero, one = [0]*deg, [1]+[0]*(deg-1)

    def fold(v):
        b = [0]*n
        for j, z in enumerate(v):
            b[j % n] += z
        for j in range(q):
            c = b[deg+j]
            for k in range(j, deg, q):
                b[k] -= c
        return [z % mod for z in b[:deg]]

    def mul(a, b):
        t = [0]*(2*deg-1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    t[i+j] += x*y
        return fold(t)

    a = fold(coeff)
    rows = [one]
    for k in range(q):
        u = [0]*n
        for j,z in enumerate(a):
            u[j*(1+k*q)%n] = z
        b = fold(u)
        nxt = []
        for j in range(min(m, len(rows))+1):
            r = mul(rows[j],b) if j < len(rows) else zero
            s = rows[j-1] if j else zero
            nxt.append([(x+y)%mod for x,y in zip(r,s)])
        rows = nxt
    assert all(x==0 for a in rows for j,x in enumerate(a) if j%q)
    return [a[::q] for a in rows]


def eval_int_poly(R, a, y):
    z = R.zero
    for c in reversed(a):
        z = R.add(R.mul(z,y),R.at(c))
    return z


def complete_packet(R, L, J, y):
    u = [eval_int_poly(R, row, y) for row in J]
    return [R.add(R.mul(L,a),b)
            for a,b in zip(u+[R.zero],[R.zero]+u)][::-1]


def parent_only_signature(q,p,precision,a,j0,j1):
    f = int(n_order(p,q))
    R,S = Ring(p,f,precision),Ring(p,f,1)
    omega = R.root(q,q)
    parts = []
    for O in orbits(range(1,q),p,q):
        y = R.power(omega,O[0])
        L = eval_int_poly(R,a,y)
        M = R.mul(R.sub(R.one,y),L)
        P = complete_packet(R,L,j0,y)
        Q = complete_packet(R,M,j1,y)
        parts.extend(parent_summary(R,S,f,P,Q,check_twist=False))
    return [signature(parts,w,p) for w in (0,1)]


def odd_parent_inverse_check(R,S,Z,A,f,H):
    n, p = len(Z), R.p
    q = isqrt(n)
    assert q*q==n and f%2
    O = list(orbits(range(1,n),p,n))
    labels = {x:k for k,L in enumerate(O) for x in L}
    D,angular,B,odd_l,odd_u,even_two = 0,1,0,0,0,0
    for k,L in enumerate(O):
        x = L[0]
        M = O[labels[-x % n]]
        y,g = M[0], len(L)
        assert x!=y and g==len(M) and g%2
        if x>y:
            continue
        a,b = R.value(A[x]),R.value(A[y])
        d = a-b
        D += g*d
        B += b
        if d%2:
            z = S.power(R.reduce(R.sub(R.one,Z[x])),(p**g-1)//2)
            assert z in (S.one,S.at(-1))
            angular *= 1 if z==S.one else -1
            if x%q:
                odd_u += 1
            else:
                odd_l += 1
        elif d%4==2:
            even_two += 1
    lo = sum(R.value(A[j]) for j in range(q,n,q))
    nu = H[0][0]
    assert lo%2==odd_l%2 and (nu-lo)%2==odd_u%2
    rho = H[0][2]*H[1][2]
    assert rho==leg(-1,p)**B*angular
    if nu%2==0:
        assert D%2==0
        assert rho*leg(-1,p)**(nu//2)==leg(-1,p)**(D//2%2)*angular
    return odd_l,odd_u,even_two

def inverse_gcd_check(R,S,Z,A,f,H):
    n,p = len(Z),R.p
    O = list(orbits(range(1,n),p,n))
    labels = {x:k for k,L in enumerate(O) for x in L}
    G,C,theta = 0,0,1
    for L in O:
        x,g = L[0],len(L)
        y = O[labels[-x % n]][0]
        a,b = R.value(A[x]),R.value(A[y])
        if x==y:
            assert g%2==0 and f%2==0
            G += g*a
        elif x<y:
            assert g%2 and f%2
            G += 2*g*min(a,b)
            C += g*abs(a-b)
            if (a-b)%2:
                z = Z[x if a>b else y]
                e = S.power(R.reduce(R.sub(R.one,z)),(p**g-1)//2)
                assert e in (S.one,S.at(-1))
                theta *= 1 if e==S.one else -1
    assert G%2==0 and G+C==H[0][0]
    assert (G//2%f==0) if f%2 else (G%f==0)
    t = p**(G//2)
    q = isqrt(n)
    assert t%q in (1,q-1)
    sigma = 1 if t%q==1 else -1
    assert H[0][2]*H[1][2]==sigma*leg(-1,p)**(G//2)*theta
    return G,C

def replay(q, p, mode, seed=0, shift=0, return_ideal=False):
    n = q*q
    assert q != p and p%2 and isprime(p) and isprime(q)
    f, e = int(n_order(p,q)), int(n_order(p,n))
    R, S = Ring(p,e,70), Ring(p,e,1)
    assert R.h == S.h
    z = R.root(n,q)
    Z = [R.one]
    for j in range(1,n):
        Z.append(R.mul(Z[-1],z))
    if mode == "actual":
        coeff = harmonic(q).copy()
        coeff[0] += shift
        W = [0]+coeff
        twist = [a-b for a,b in zip(coeff+[0],W)]
        J0 = relative_cyclotomic_jets(q,coeff,R.mod,q)
        J1 = relative_cyclotomic_jets(q,twist,R.mod,q)
        # The same truncated interface supports the corank-two low-cost branch.
        assert relative_cyclotomic_jets(q,coeff,R.mod,2)==J0[:3]
        assert relative_cyclotomic_jets(q,twist,R.mod,2)==J1[:3]
        A = [R.zero]
        for x in Z[1:]:
            a = R.zero
            for c in reversed(coeff):
                a = R.add(R.mul(a,x),R.at(c))
            A.append(a)
    elif mode == "channels":
        assert (q,p)==(5,151) and seed%q and seed not in (2,n-2)
        A = [R.zero]+[R.one]*(n-1)
        A[q], A[seed], A[2] = R.at(p), R.at(p), R.at(p*p)
    else:
        rng = Random(seed)
        A = [R.zero]*n
        for O in orbits(range(1,n),p,n):
            d, c = rng.randrange(6), rng.randrange(p)
            if R.value(R.add(Z[O[0]],R.at(c))) > 0:
                c += 1
            for j in O:
                A[j] = R.mul(R.at(p**d),R.add(Z[j],R.at(c)))
    B = [R.mul(R.sub(R.one,x),a) for x,a in zip(Z,A)]
    parts, hitrows = [], []
    for O in orbits(range(1,q),p,q):
        h = O[0]
        J = [q*h]+[h+k*q for k in range(q)]
        aa, bb = [A[j] for j in J], [B[j] for j in J]
        P, Q = packet(R,aa), packet(R,bb)
        if mode == "actual":
            for L,J,K in [(aa[0],J0,P),(bb[0],J1,Q)]:
                assert complete_packet(R,L,J,Z[q*h])==K
        parts.extend(parent_summary(R,S,f,P,Q))
        k = sum(R.value(a)>0 for a in aa)
        if k:
            hitrows.append((k, P, Q))
    H = [signature(parts,w,p) for w in (0,1)]
    assert H == [full_signature(R,S,Z,U,p) for U in (A,B)], (q,p,mode,seed,shift,H)
    if mode == "actual":
        assert H == parent_only_signature(q,p,R.precision,coeff,J0,J1)
    assert H[0][:2] == H[1][:2]  # total twist is n=q^2
    if f%2==0:
        z = H[0][0]
        assert z%f==0
        eps = (-1)**((p**(f//2)+1)//2)
        assert H[0][2]*H[1][2]==eps**(z//f)
        if f%4==2:
            lo = sum(R.value(A[j]) for j in range(q,n,q))
            hi = z-lo
            assert ((hi-lo)%4==2) == (z//f%2==1)
    square = H[0][0]%2==0 and H[0][1]==1
    if f%2:
        odd_l,odd_u,even_two = odd_parent_inverse_check(R,S,Z,A,f,H)
        if mode=="channels":
            assert square and (odd_l,odd_u,even_two)==(1,1,1)
    weights = [0 if R.value(a)==0 else R.value(a) for a in A[1:]]
    case = None
    if f==e==1 and sum(a>0 for a in weights)==2 and all(a%2 for a in weights if a):
        # Complete two-contact formula, independently from the Newton calculation.
        ns = [len(hitrows), sorted(k for k,_,_ in hitrows)]
        assert ns in ([1,[2]],[2,[1,1]])
        unhit = []
        for h in range(1,q):
            J = [q*h]+[h+k*q for k in range(q)]
            if all(R.value(A[j])==0 for j in J):
                unhit.extend(J)
        regular = 1
        for j in unhit:
            regular = regular * R.reduce(A[j])[0] % p
        for w in (0,1):
            m = regular
            for k,P,Q in hitrows:
                row = (P,Q)[w]
                m = m * R.reduce(row[q+1-k])[0] % p
            if square:
                assert leg(-m,p)==H[w][2]
        case = "vertical" if len(hitrows)==1 else "horizontal"
    g,c = inverse_gcd_check(R,S,Z,A,f,H)
    result = (f,e,H,sum(a>0 for a in weights),square,case)
    return (result,(g,c)) if return_ideal else result

def global_fold_controls():
    """Formal square-model inputs, not claims that actual W is square."""
    rng = Random(20261212)
    n = 0
    for q in (3,5,7,13,17,41,73):
        P = [p for p in primerange(3,100) if p!=q]
        for _ in range(12):
            M, odd_part, product, folded = 1,1,1,1
            for p in rng.sample(P,9):
                f = int(n_order(p,q))
                v = f*rng.randrange(7)*(1 if f%2==0 else 2)
                a = p**(v//2)
                M *= a
                if f%2==0:
                    eps = (-1)**((p**(f//2)+1)//2)
                    product *= eps**(v//f)
                else:
                    # The unresolved local ratio remains an independent input.
                    rho = rng.choice((-1,1))
                    product *= rho
                    folded *= rho*(-1)**((a-1)//2)
                    odd_part *= a
            assert M%q in (1,q-1) and odd_part%q==1
            sigma = 1 if M%q==1 else -1
            assert product==sigma*(-1)**((M-1)//2)*folded
            n += 1
    print("conditional global even-parent scalar folds",n,flush=True)


if __name__ == "__main__":
    global_fold_controls()
    regimes = set()
    nc = 0
    for q,p in [(3,7),(3,17),(3,19),(3,5),(3,11),(5,7),(5,31),(5,149),
                (5,151),(5,199),(7,97),(7,197),(7,29)]:
        for j in range(8):
            f,e,H,h,s,c = replay(q,p,"synthetic",seed=j)
            regimes.add((f,e//f))
            nc += 1
    assert (1,1) in regimes and (2,1) in regimes and (4,1) in regimes and (2,3) in regimes
    print("exact arbitrary-depth synthetic trace comparisons",nc,"regimes",sorted(regimes),flush=True)
    rs = [(j,replay(5,151,"channels",seed=j)[2]) for j in (1,3,4,6,7,8,9)]
    assert {R[0][2]*R[1][2] for _,R in rs}=={-1,1}
    print("both sign ratios for synthetic shared-odd plus gap-two channels",rs,flush=True)
    for q,p in [(3,7),(3,17),(5,7),(5,31),(5,149),(5,151),(5,199),(7,97),(7,197)]:
        print("actual constant-one",q,p,replay(q,p,"actual"),flush=True)
    for p,c,t in [(151,22656,"horizontal"),(151,22737,"vertical"),
                  (151,22688,"horizontal"),(251,62980,"vertical"),(251,62899,"vertical")]:
        x = replay(5,p,"actual",shift=c)
        assert x[-1]==t and x[-2],(p,c,x)
        print("derivative-preserving shifts, not target",p,c,x,flush=True)
