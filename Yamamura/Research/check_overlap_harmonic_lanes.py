"""Exact overlap minors and factorization-free certificates for clipped harmonic bands."""
from functools import lru_cache
from itertools import combinations
from math import factorial, gcd, isqrt, lcm, prod
import argparse
import platform
import resource
import time

from flint import fmpz_mat, fmpz_poly, nmod_mat, nmod_poly
import flint


def prime(p):
    return p >= 2 and all(p % j for j in range(2,isqrt(p)+1))


def top(roots, k):
    c = [1]+[0]*k
    for v in roots:
        for i in range(k,0,-1):
            c[i] += v*c[i-1]
    return c


@lru_cache(None)
def rows(q, offset, deficit, k):
    t, r = 2*q-offset, q-deficit
    assert 0 < r < t
    h = offset-1-deficit
    assert h == q-1-(t-r)
    P = top((-i for i in range(1,r+1)),k)
    B = top([t*q,*(-i for i in range(r+1,t+1))],k)
    D = top((t*j for j in range(q)),k)
    return [[*[P[i-j] if i>=j else 0 for j in range(deficit+1)],
             *[B[i-j] if i>=j else 0 for j in range(h+1)],
             D[i]] for i in range(k+1)]


@lru_cache(None)
def projected_values(q,offset,deficit):
    # One rational solve gives the determinants of every one-row
    # replacement. The direct determinant fallback covers singular pivots.
    n=offset+2
    aa=rows(q,offset,deficit,n+1)
    A=fmpz_mat(aa[:n])
    det=A.det()
    if not det:
        return None
    mult=A.transpose().solve(fmpz_mat(aa[n:]).transpose())*det
    patches=[]
    for i in range(n):
        assert mult[i,0].denominator==1 and mult[i,1].denominator==1
        sign=(-1)**(n-1-i)
        patches.append((sign*int(mult[i,0].numerator),sign*int(mult[i,1].numerator)))
    return int(det),patches


def interpolate(offset, deficit, ii):
    # m_i = 2*i for the two numerator blocks, 3*i for D.
    # Incorporate all forced column shifts before bounding the determinant.
    k = max(ii)
    h = offset-1-deficit
    bound = 2*sum(ii)-deficit*(deficit+1)-h*(h+1)+k
    start = max(offset+1,k+1)
    L = factorial(bound)

    n=offset+2
    omitted=next((j for j in range(n) if j not in ii),None)
    extra=None if omitted is None else ii[-1]-n

    def direct_value(q):
        A=rows(q,offset,deficit,k)
        return int(fmpz_mat([A[i] for i in ii]).det())

    def value(q):
        proj=projected_values(q,offset,deficit)
        if proj is None:
            return direct_value(q)
        det,patches=proj
        return det if omitted is None else patches[omitted][extra]

    v = [value(q) for q in range(start,start+bound+3)]
    H, fall = fmpz_poly(), fmpz_poly([1])
    for j in range(bound+1):
        H += fall*(v[0]*(L//factorial(j)))
        fall *= fmpz_poly([-start-j,1])
        v = [a-b for a,b in zip(v[1:],v)]
    assert not any(v)
    # Independent exact comparisons at the evaluation points on both sides
    # of the first sample and far outside the interpolation segment.
    for q in (offset+2, start+bound+17):
        assert H(q) == L*direct_value(q)
    return H, bound


def strip(z,bound):
    assert z > 0
    for j in range(2,bound+1):
        while z%j==0:
            z//=j
        if z == 1:
            break
    return z


class Split(Exception):
    pass


def by_unit_remainders(H, mod):
    # All Euclidean operations specialize correctly at every p|mod.
    # A nonunit pivot splits the modulus; coprimality of parts is not needed.
    def reduce(f):
        return fmpz_poly([int(c)%mod for c in f.coeffs()])

    g = fmpz_poly()
    for f in H:
        a,b = g,reduce(f)
        while b:
            v = int(b.leading_coefficient())
            sep = gcd(v,mod)
            if sep != 1:
                raise Split(sep)
            b = reduce(b*pow(v,-1,mod))
            a,b = b,reduce(a%b)
        g = a
        if g.degree() == 0:
            break
    return g


def composite_support(H, N, offset, deficit):
    Q = fmpz_poly([1])
    for q in range(1,offset+2):
        Q *= fmpz_poly([-q,1])
    stack = [N]
    leaves = 0
    while stack:
        mod = stack.pop()
        if mod == 1:
            continue
        try:
            g = by_unit_remainders(H,mod)
        except Split as e:
            s, = e.args
            assert 1 < s < mod and mod%s == 0
            stack.extend((s,mod//s))
            continue
        assert g and g.leading_coefficient() == 1
        leaves += 1
        if g.degree() == 0:
            continue
        z = Q%g
        for _ in range(2*g.degree()+2):
            if not z:
                break
            z = fmpz_poly([int(c)%mod for c in ((z*Q)%g).coeffs()])
        if z:
            # Small prime leaves may have unrelated modular roots outside
            # the actual integer domain (notably p=863 at offset 23).
            assert mod <= 10**7 and prime(mod), (offset,deficit,mod,g)
            ok = all(int(g(q))%mod!=0 for q in range(offset+2,isqrt(mod)+1)
                     if (2*q-offset)*q+q-deficit < mod)
            assert ok,(offset,deficit,mod,g)
            print('extra small-prime leaf:',offset,deficit,mod,g,flush=True)
    return leaves


def lane(offset, deficit):
    n = offset+2
    qmin = offset+2
    bmin = (2*qmin-offset)*qmin+qmin-deficit
    polynomials = []
    for ii in combinations(range(n+2),n):
        # At most one added row: a linear-size family of projection minors.
        if n in ii and n+1 in ii:
            continue
        f, bound = interpolate(offset,deficit,ii)
        # The scaling factorial and any stripped content are units at p>b.
        assert bound <= bmin
        if f:
            content = int(f.content())
            assert strip(content,bmin)==1
            polynomials.append(f//content)
    base = fmpz_poly()
    for f in polynomials:
        base = base.gcd(f)
    assert base and base.leading_coefficient()==1
    # Check by explicit linear-factor division rather than factorization.
    leftover = base
    for q in range(offset+2):
        F = fmpz_poly([-q,1])
        while leftover.degree()>0 and leftover(q)==0:
            leftover = leftover//F
    assert leftover==1
    H = [f//base for f in polynomials]
    assert all(a*base==b for a,b in zip(H,polynomials))
    # Every common root forces the nonzero integer R to vanish modulo p.
    R = 0
    for h in H[1:]:
        R = gcd(R,abs(int(H[0].resultant(h))))
        if R == 1:
            break
    N = strip(R,bmin)
    leaves = composite_support(H,N,offset,deficit)
    rows.cache_clear()
    projected_values.cache_clear()
    return len(polynomials),len(str(N)),leaves


def cleared_rows(t,b):
    ps = []
    for i in range(1,t+1):
        js = list(range(i,b+1,t))
        L = lcm(*js)
        ps.append(fmpz_poly([L//j for j in js]))
    return ps


def row_support(t,b):
    ps = cleared_rows(t,b)
    g = 0
    for P in ps[1:]:
        g = gcd(g,abs(int(P.resultant(ps[0]))))
        if g == 1:
            break
    return strip(g,b)


def small_controls(M):
    count = 0
    for offset in range(7,M+1,2):
        q,t = offset+1,offset+2
        for d in range(1,offset-1):
            assert row_support(t,t*q+q-d)==1
            count += 1
    low = 0
    for t in range(3,M+3,2):
        for b in range(t*t+1,(t*t+(M+3)*t+2-M)//2):
            if (t,b)==(3,10):
                assert row_support(t,b)==121
                ps = cleared_rows(t,b)
                f = nmod_poly([int(c) for c in ps[0].coeffs()],11)
                for P in ps[1:]:
                    f = f.gcd(nmod_poly([int(c) for c in P.coeffs()],11))
                assert f==nmod_poly([-1,1],11)
            else:
                assert row_support(t,b)==1
            low += 1
    print('exact finite cases:',count,'first quotients,',low,'small-t high quotients',flush=True)


def adversarial_rank():
    t,q,r,p = 9,8,3,131
    b = t*q+r
    A = nmod_mat([[pow(i+t*j,-1,p) if i+t*j<=b else 0 for j in range(q+1)]
                  for i in range(1,t+1)],p)
    N,d = A.nullspace()
    w = [int(N[i,0]) for i in range(q+1)]
    assert A.rank()==8 and d==1 and w==[60,119,107,6,116,31,2,62,1]
    assert (w[0]*w[2]-w[1]**2)%p != 0
    s,k,e = 3824042917977,83,11
    n = s*s
    assert prime(p) and s%18==9
    assert pow(p,6,9)==1 and all(pow(p,i,9)!=1 for i in (2,3))
    assert pow(p,54,81)==1 and all(pow(p,i,81)!=1 for i in (18,27))
    assert 6*2**k<=4*n<7*2**k and b*p**e<=n<(b+1)*p**e
    print('actual rank defect:',(s,p,k,e),'and nongeometric one-dimensional kernel',flush=True)


def actual_anchors(M):
    t = 127
    ps = [p for p in range(9000,15000)
          if p%t==1 and p%(t*t)!=1 and prime(p)]
    nanchors = 0
    assert prime(t)
    for offset in range(7,M+1,2):
        q = (t+offset)//2
        for d in range(1,offset-1):
            b = t*q+q-d
            for e,p in ((e,p) for e in range(1,20) for p in ps):
                L,U=b*p**e,(b+1)*p**e-1
                k=L.bit_length()-1
                lo=max(L,(6*2**k+3)//4)
                hi=min(U,(7*2**k-1)//4)
                s=((isqrt(lo-1)+t)//t | 1)*t
                if s*s>hi or s%(t*t)==0:
                    continue
                C=nmod_poly([1]*t,p)
                js=list(range(1,b+1,t))
                H=nmod_poly([pow(j,-1,p) for j in js],p)
                if C.gcd(H).degree()!=0:
                    continue
                assert b*p**e<=s*s<(b+1)*p**e and pow(p,t,t*t)==1
                nanchors += 1
                break
            else:
                raise AssertionError((offset,d,b))
    print('actual strict-Q3 length-127 independent first-row gcd controls:',nanchors,flush=True)


def divided_difference_scan(limit):
    # Direct criterion for the clipped matrix itself, not just geometric
    # weights. Use a common denominator supported at primes <= b.
    checked = 0
    for t in range(3,limit+1):
        for q in range(1,t-1):
            K=t*q
            for r in range(max(1,t-q+1),q+1):
                b=K+r
                h=q-1-(t-r)
                D=[prod(i+t*j for j in range(q)) for i in range(1,r+1)]
                E=[(i+K)*prod(j-i for j in range(r+1,t+1)) for i in range(1,r+1)]
                L=lcm(*E)
                a=[u*(L//v) for u,v in zip(D,E)]
                z=0
                for j in range(1,r):
                    a=[x-y for x,y in zip(a[1:],a)]
                    if j<=h:
                        continue
                    z=gcd(z,abs(a[0]))
                    if z==1:
                        break
                assert strip(z,b)==1, (t,q,r,b,z)
                checked += 1
    print('all-characteristic direct full-rank controls:',checked,'t through',limit,flush=True)


def two_moment_scan(limit):
    # The narrowest nonsquare matrix q=t-2. In (2) it has only the two
    # moments a=0,1. Use a *prefix* common denominator to avoid importing a
    # prime that is greater than the current digit.
    sieve=bytearray([1])*(limit*limit+1)
    sieve[:2]=bytes(2)
    for i in range(2,isqrt(limit*limit)+1):
        if sieve[i]:
            sieve[i*i::i]=bytes((limit*limit-i*i)//i+1)
    primes=[p for p in range(2,len(sieve)) if sieve[p]]
    checked=0
    for t in range(5,limit+1):
        q=t-2
        K=t*q
        A=B=0
        L=1
        choose=1
        for i in range(1,q+1):
            D=prod(i+t*j for j in range(q))
            new=lcm(L,K+i)
            wi=(-1)**(t-i)*choose*D*(new//(K+i))
            A=A*(new//L)+wi
            B=B*(new//L)+i*wi
            L=new
            choose=choose*(t-i)//i
            if i<3:
                continue
            z=gcd(A,B)
            assert z
            while (g:=gcd(z,L))>1:
                z//=g
            for p in primes:
                if z==1 or p>K+i:
                    break
                while z%p==0:
                    z//=p
            assert z==1,(t,q,i,z)
            checked+=1
    print('two-prefix-moment controls:',checked,'t through',limit,flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-offset',type=int,default=21,choices=range(7,22,2))
    parser.add_argument('--min-offset',type=int,default=7,choices=range(7,22,2))
    parser.add_argument('--rank-scan',type=int,
                        help='run only the independent divided-difference full-rank ledger through t')
    parser.add_argument('--two-moment-scan',type=int,
                        help='run only the q=t-2 prefix-moment ledger through t')
    args=parser.parse_args()
    start = time.monotonic()
    if args.rank_scan is not None:
        divided_difference_scan(args.rank_scan)
        print('PASS rank scan',f'{time.monotonic()-start:.2f}s',
              resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'KiB')
        return
    if args.two_moment_scan is not None:
        two_moment_scan(args.two_moment_scan)
        print('PASS two-moment scan',f'{time.monotonic()-start:.2f}s',
              resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'KiB')
        return
    M = args.max_offset
    small_controls(M)
    adversarial_rank()
    actual_anchors(M)
    tot = 0
    assert args.min_offset <= M
    for offset in range(args.min_offset,M+1,2):
        data = [lane(offset,d) for d in range(1,offset-1)]
        tot += sum(x[0] for x in data)
        print('offset',offset,'shapes',len(data),'nonzero minors',sum(x[0] for x in data),
              'max composite digits',max(x[1] for x in data),'branches',sum(x[2] for x in data),
              'elapsed',round(time.monotonic()-start,2),flush=True)
    print('PASS',tot,'minors',platform.python_version(),flint.__version__,
          f'{time.monotonic()-start:.2f}s',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'KiB')


if __name__ == '__main__':
    main()
