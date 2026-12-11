"""Exact fixed-field Frobenius trace obstructions for prime-power conductors."""
from math import gcd, lcm

from sympy import Matrix, Poly, Symbol, cyclotomic_poly, divisors, factorint, n_order, nthroot_mod, primerange

X = Symbol("X")


def orbits(m, h):
    seen = set()
    out = []
    for a in range(m):
        if a not in seen:
            row = [a]
            b = h*a % m
            while b != a:
                row.append(b)
                b = h*b % m
            seen.update(row)
            out.append(row)
    return out


def exact_coeffs(n, d):
    assert n%d == 0
    l = lcm(*range(1,n+1))
    a = [l]+[0]*(d-1)
    for k in range(1,n+1):
        a[k%d] += l//k
    return a


def integer_poly(a):
    return Poly.from_list(a[::-1],X)


def phi(q,d):
    return Poly(sum(X**(i*(d//q)) for i in range(q)),X)


def direct_norm(q,a):
    return int(phi(q,len(a)).resultant(integer_poly(a)))


def generator(d,ell):
    return next(x for x in range(2,d) if pow(x,ell,d)==1)


class FixedField:
    def __init__(self,q,d,h):
        self.d = d
        self.h = h
        self.q = q
        self.orbits = orbits(d,h)
        self.ell = max(map(len,self.orbits))
        tags = {}
        for row in self.orbits:
            j = min(i % (d//q) for i in row)
            tags.setdefault(j,[]).append(row)
        self.nonpivot = []
        for rows in tags.values():
            pivot = rows[-1][0]
            self.nonpivot += [(row,pivot) for row in rows[:-1]]
        self.rank = len(self.nonpivot)
        assert d-d//q == self.rank*self.ell
        self.powers = [pow(h,k,d) for k in range(self.ell)]

    def trace(self,a,j):
        d = self.d
        out = [0]*d
        for h in self.powers:
            for u,c in enumerate(a):
                out[(u+j)*h%d] += c
        return out

    def columns(self,b):
        d = self.d
        cols = []
        for support,_ in self.nonpivot:
            cols.append([sum(b[(row[0]-i)%d]-b[(pivot-i)%d] for i in support)
                         for row,pivot in self.nonpivot])
        return cols

    def norm(self,b):
        return int(Matrix(self.columns(b)).det(method="domain-ge"))


def uord(p,d):
    return int(n_order(p,d)) if d>1 else 1


def vp(x,q):
    v = 0
    while x%q==0:
        x //= q
        v += 1
    return v


def kernel(p,d):
    t = 1
    for q,e in factorint(d).items():
        if e==1:
            continue
        dq = q**e
        w = vp(uord(p,dq),q)
        z = vp(uord(p,d//dq),q)
        t *= q**max(w-z,0)
    return t


def kernel_by_enumeration(p,d,sub):
    t = 1
    for q,e in factorint(d).items():
        for a in range(1,e):
            base = d//q**a
            if {1+j*base for j in range(q**a)} <= sub:
                t *= q
            else:
                break
    return t


def mod_gcd_deg(a,P,p):
    return Poly(a, X, modulus=p).gcd(Poly(P,X,modulus=p)).degree()


def capacity_controls():
    rows = tested = 0
    for n in (25,49,81,121,225,441,841,1225):
        for d in divisors(n)[1:]:
            P = cyclotomic_poly(d,X)
            a0 = None
            for p in primerange(2,n+80):
                if n%p == 0:
                    continue
                f = uord(p,d)
                t = kernel(p,d)
                sub = {pow(p,k,d) for k in range(f)}
                assert t==kernel_by_enumeration(p,d,sub)
                assert f==t*uord(p,d//t)
                if f*(t+1)>n and (p>n or rows%149==0):
                    if a0 is None:
                        a0 = integer_poly(exact_coeffs(n,d))
                    assert mod_gcd_deg(a0,P,p)==0
                    tested += 1
                rows += 1
    # Same local q-part but different effective CRT kernels.
    assert (uord(11,9),uord(11,7),uord(11,63),kernel(11,63))==(6,3,6,1)
    assert (uord(29,9),uord(29,7),uord(29,63),kernel(29,63))==(6,1,6,3)
    # Actual composite-root Q3 example: true kernel 7, not naive 21.
    assert (uord(443,441),kernel(443,441))==(42,7)
    assert 42*(7+1)==336<441<42*(21+1)
    assert (uord(461,441),kernel(461,441))==(42,21)
    return rows,tested


def controls():
    A = {}
    comparisons = 0
    for n,q,ds in [(21,7,(7,)),(25,5,(5,25)),(49,7,(7,49)),
                   (81,3,(3,9)),(121,11,(11,121)),(441,7,(7,49))]:
        for d in ds:
            for ell in factorint(d-d//q):
                if ell==q: # handled by the all-prime capacity at prime squares
                    continue
                K = FixedField(q,d,generator(d,ell))
                a = exact_coeffs(n,d)
                vals = []
                for j in (0,1):
                    v = K.trace(a,j)
                    b = K.norm(v)
                    vals.append(b)
                    if d<50:
                        assert direct_norm(q,v)==b**ell
                        comparisons += 1
                A[n,d,ell] = gcd(*vals)
    assert [A[49,7,2],A[49,7,3],A[49,49,2],A[49,49,3]]==[1,4,1,1]
    assert [A[25,5,2],A[25,25,2]]==[1,1]
    assert [A[121,11,2],A[121,11,5],A[121,121,2],A[121,121,5]]==[1,3,1,6561]
    a = integer_poly(exact_coeffs(121,121))
    assert mod_gcd_deg(a,phi(11,121),3)==0
    assert mod_gcd_deg(a,phi(11,11),3)==0
    assert [A[441,7,2],A[441,7,3],A[441,49,2],A[441,49,3]]==[13,4,1,1]
    a = integer_poly(exact_coeffs(441,7))
    assert mod_gcd_deg(a,phi(7,7),13)==0
    # Actual reciprocal H-orbit; the finite fixed-field cut must retain p=41.
    n,d,p = 21,7,41
    a = exact_coeffs(n,d)
    assert A[n,d,2]%p==0
    P = Poly(phi(d,d),modulus=p)
    assert (P.gcd(Poly(integer_poly(a),modulus=p))
             .gcd(Poly(integer_poly([a[-j%d] for j in range(d)]),modulus=p))).degree()==2
    # Two private split-jump lower witnesses: verify the lower value to p²,
    # without constructing any upper resultant or upper torsion factor.
    for q,p in ((7,88725463),(29,9281)):
        n=q*q
        assert uord(p,q)==1 and uord(p,n)==q
        a=exact_coeffs(n,q)
        roots=[int(x) for x in nthroot_mod(1,q,p,all_roots=True) if x!=1]
        assert len(roots)==q-1
        active=[x for x in roots if sum(c*pow(x,i,p) for i,c in enumerate(a))%p==0]
        assert len(active)==1
        x=active[0]
        m=p*p
        x+=p*(-((pow(x,q,m)-1)//p)*pow(q*x**(q-1),-1,p)%p)
        assert pow(x,q,m)==1
        v=sum((c%m)*pow(x,i,m) for i,c in enumerate(a))%m
        assert v%p==0 and v!=0
    print(f"{len(A)} fixed-field cuts, {comparisons} full norm comparisons;",
          "retained actual (n,d,p)=(21,7,41)")
    rows,tested=capacity_controls()
    print(f"{rows} CRT subgroup comparisons, {tested} rejected actual mod-p gcd controls")


if __name__ == "__main__":
    controls()
