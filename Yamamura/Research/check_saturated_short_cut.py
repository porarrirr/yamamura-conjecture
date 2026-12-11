"""Integer polynomial witnesses for the complementary short-row boundary."""
from functools import cache
from math import factorial, gcd, lcm
import platform
import resource
import time

from flint import fmpz_mat, fmpq, fmpq_mat
import flint
import sympy as sp

m, t, X = sp.symbols("m t X")


@cache
def power_sum(j):
    expr = sp.expand((sp.bernoulli(j+1, m)-sp.bernoulli(j+1))/(j+1))
    assert expr.subs(m, 0) == 0
    assert sp.expand(expr.subs(m, m+1)-expr-m**j) == 0
    return expr


@cache
def e(k):
    if not k:
        return sp.S.One
    return sp.factor(sum((-1)**(j-1)*e(k-j)*power_sum(j)
                         for j in range(1, k+1))/k)


def c(k):
    return e(k)+m*e(k-1) if k else sp.S.One


def falling_binom(n, k):
    return sp.Rational(1, factorial(k))*sp.prod(n-i for i in range(k))


def a(k):
    return sp.expand(sum(e(j)*falling_binom(m-j, k-j)*(-t)**(k-j)
                         for j in range(k+1)))


def moment_row(k):
    K = t*(m+1)
    return (t**k*c(k)-e(k), -K*t**(k-1)*c(k-1), a(k)+K*a(k-1)-t**k*c(k))


def minor(k):
    a0,b0,c0 = moment_row(1)
    a1,b1,c1 = moment_row(2)
    a2,b2,c2 = moment_row(k)
    det = sp.expand(a0*(b1*c2-c1*b2)-b0*(a1*c2-c1*a2)+c0*(a1*b2-b1*a2))
    scale = {3:192, 4:5760, 5:138240, 6:5806080}[k]
    prefactor = -m**2*t**2*(m+1)*sp.prod(m-i for i in range(1,k-1))
    f = sp.Poly(sp.cancel(scale*det/prefactor),m,t,domain=sp.ZZ)
    assert sp.expand(scale*det-prefactor*f.as_expr()) == 0
    return f


def monoms(d):
    return [(i,k-i) for k in reversed(range(d+1)) for i in reversed(range(k+1))]


def certificates():
    # A fixed degree-18 coefficient matrix. HNF is only used to FIND
    # integer identities; the final integer matrix equalities verify them.
    d = 18
    mons = monoms(d)
    ix = {a:i for i,a in enumerate(mons)}
    rows = []
    for f in map(minor, (3,4,5,6)):
        for i,j in monoms(d-f.total_degree()):
            row = [0]*len(mons)
            for (a0,b0),u in f.terms():
                row[ix[a0+i,b0+j]] = int(u)
            rows.append(row)
    assert (len(rows),len(mons)) == (122,190)
    A = fmpz_mat(rows)
    H,T = A.hnf(transform=True)
    assert H == T*A
    targets = (t*(t-1)*(t+1)**2*(7*t+2),
               (t+1)*(270*m+413*t**3+405*t**2-548*t-270))
    scales = []
    for expr in targets:
        w = [0]*len(mons)
        for mon,k in sp.Poly(expr,m,t).terms():
            w[ix[mon]] = int(k)
        v = list(map(fmpq,w))
        weights = [fmpq(0)]*len(rows)
        for j in range(len(rows)):
            k = next((i for i in range(len(mons)) if H[j,i]),None)
            if k is None:
                break
            u = v[k]/H[j,k]
            weights[j] = u
            if u:
                for i in range(k,len(mons)):
                    v[i] -= u*H[j,i]
        assert not any(v)
        mult = fmpq_mat([weights])*fmpq_mat(T)
        scale = lcm(*(int(u.denominator) for u in mult.entries()))
        integer_weights = fmpz_mat([[int(u.numerator)*(scale//int(u.denominator))
                                    for u in mult.entries()]])
        assert integer_weights*A == fmpz_mat([[scale*u for u in w]])
        scales.append(scale)
    assert scales == [69120, 276480]
    hB = sp.div(targets[1], t+1, t)[0]
    assert sp.expand(7*hB-630*(3*m-1)-7*(7*t+2)*(59*t**2+41*t-90))==0
    print("integer identity scales",scales,"matrix",A.nrows(),A.ncols())


def cleared_rows(t0,b):
    rows = []
    for i in range(1,t0+1):
        js = list(range(i,b+1,t0))
        L = lcm(*js)
        rows.append(sp.Poly.from_list([L//a for a in js[::-1]],X))
    return rows


def small():
    checked = 0
    for m0 in range(1,5):
        for t0 in range(m0+2,2*m0+1):
            b = t0*(m0+2)-m0
            rows = cleared_rows(t0,b)
            g = 0
            for P in rows[1:]:
                g = gcd(g,abs(int(rows[0].resultant(P))))
            assert g
            for p in sp.primerange(2,b+1):
                while g%p==0:
                    g//=p
            assert g==1
            checked += 1
    assert checked == 6
    rows = cleared_rows(3,10)
    assert gcd(*(int(rows[0].resultant(P)) for P in rows[1:])) == 484
    rr = [sp.Poly(P.as_expr(),X,modulus=11) for P in rows]
    assert sp.gcd(sp.gcd(*rr[:2]),rr[2]).as_expr() == X-1
    print("small prime-support ledgers",checked,"plus (t,b,p,y)=(3,10,11,1)")


def anchor():
    p,t0,m0,stem=11177,127,81,120852057
    b=t0*(m0+2)-m0
    n=stem**2
    assert b==10460 and stem%254==127
    assert 6*2**53<=4*n<7*2**53 and b*p**3<=n<(b+1)*p**3
    assert sp.isprime(p) and sp.isprime(t0)
    assert p%t0==1 and p%(t0*t0)!=1 and pow(p,t0,t0*t0)==1
    # Last row independently avoids all primitive base roots, without
    # invoking the general identities.
    js=list(range(t0,b+1,t0))
    f=sp.Poly.from_list([pow(i,-1,p) for i in js[::-1]],X,modulus=p)
    cyclo=sp.Poly.from_list([1]*t0,X,modulus=p)
    assert sp.gcd(f,cyclo).degree()==0
    print("actual Q3",n,"probe",p,"digit",b,"relative length",t0)


if __name__=="__main__":
    start=time.monotonic()
    certificates()
    small()
    anchor()
    print(platform.python_version(),sp.__version__,flint.__version__,
          f"{time.monotonic()-start:.2f}s",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,"KiB")
