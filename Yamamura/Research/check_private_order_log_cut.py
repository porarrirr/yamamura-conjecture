"""Exact finite checks; not an implementation of the asymptotic prime theorem."""
from fractions import Fraction
from math import isqrt, lcm
from sys import version


def primes_through(n):
    a = bytearray(b"\1") * (n + 1)
    a[:2] = b"\0\0"
    for p in range(2, isqrt(n) + 1):
        if a[p]:
            a[p*p::p] = bytes((n - p*p)//p + 1)
    return [i for i, yes in enumerate(a) if yes]


def factors(n, ps):
    for q in ps:
        if q*q > n:
            break
        if n % q == 0:
            yield q
            while n % q == 0:
                n //= q
    if n > 1:
        yield n


def chi(x, p):
    z = pow(x % p, (p-1)//2, p)
    assert z in (0, 1, p-1)
    return -1 if z == p-1 else z


def packet(m, p):
    return chi((pow(-2, m, p)-1) * pow(-3, -1, p), p)


def resultant(a, b, p):
    ans = 1
    while len(b) > 1:
        m, n = len(a)-1, len(b)-1
        rem = a[:]
        inv = pow(b[-1], -1, p)
        while len(rem) >= len(b):
            z, t = rem[-1]*inv % p, len(rem)-len(b)
            for i, v in enumerate(b):
                rem[t+i] = (rem[t+i]-z*v) % p
            while rem and rem[-1] == 0:
                rem.pop()
        if not rem:
            return 0
        ans = ans * (-1)**(m*n) * pow(b[-1], m+1-len(rem), p) % p
        a, b = b, rem
    return ans * pow(b[0], len(a)-1, p) % p


def dense(s, p, e, m):
    n, pe = s*s, p**e
    a = [0]
    for j in range(1, n+1):
        k, f = j, 0
        while k % p == 0:
            k //= p
            f += 1
        assert f <= e
        a.append(pow(k, -1, p) if f == e else 0)
    while a[-1] == 0:
        a.pop()
    return chi(resultant([1]*m, a, p), p)


def rank(vs):
    basis = {}
    for v in vs:
        while v:
            i = v.bit_length()-1
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)


def jacobi(a, n):
    assert n>0 and n%2==1
    a %= n
    sign = 1
    while a:
        while a%2==0:
            a //= 2
            if n%8 in (3,5):
                sign = -sign
        if a%4 == n%4 == 3:
            sign = -sign
        a,n = n%a,a
    return sign if n==1 else 0


def dual_mask(nuisance, target):
    """Solve the linear equations for an independently verifiable mask."""
    pivots = {}
    for value, rhs in [(v, 0) for v in nuisance] + [(target, 1)]:
        while value:
            bit = value.bit_length()-1
            if bit not in pivots:
                pivots[bit] = value, rhs
                break
            v, a = pivots[bit]
            value ^= v
            rhs ^= a
        else:
            assert rhs == 0
    mask = 0
    for bit, (v, rhs) in sorted(pivots.items()):
        if ((v & mask).bit_count() % 2) != rhs:
            mask |= 1 << bit
    assert all((mask & v).bit_count() % 2 == 0 for v in nuisance)
    assert (mask & target).bit_count() % 2 == 1
    return mask


def anchor():
    k, e, y = 34, 2, 199
    N = 1 << k
    ps = primes_through(isqrt(7*N//10)+1)
    probes = []
    taken = set()
    for p in ps:
        if p % 8 != 3 or not (3*N <= 5*p**e and 10*p**e <= 7*N):
            continue
        q = max(factors(p-1, ps))
        if q**5 <= p**3 or q in taken or pow(-2, (p-1)//q, p) == 1:
            continue
        probes.append((p,q))
        taken.add(q)
    assert len(probes) == 95
    columns = {ell: [chi(ell,p) for p,_ in probes] for ell in ps if ell <= y}
    def check(s, certify=False):
        ap = [packet(s,p) for p,_ in probes]
        jp = [packet(s*s,p) for p,_ in probes]
        summaries = []
        for values in (ap,jp,[a*j for a,j in zip(ap,jp)]):
            idx = [i for i,v in enumerate(values) if v]
            vec = lambda v: sum(1<<j for j,i in enumerate(idx) if v[i] == -1)
            nuisance = [vec(v) for v in columns.values()]
            base = rank(nuisance)
            augmented = rank(nuisance + [vec(values)])
            summaries.append((len(probes)-len(idx),base,augmented))
            if certify:
                mask = dual_mask(nuisance,vec(values))
                selected = [i for j,i in enumerate(idx) if mask >> j & 1]
                modulus = 1
                for i in selected:
                    modulus *= probes[i][0]
                # Whole composite-modulus Jacobi replay via a different algorithm.
                for ell in columns:
                    assert jacobi(ell,modulus)==1
                assert sum(values[i]==-1 for i in selected)%2 == 1
        return summaries
    s0 = isqrt(3*N//2)
    s0 += 1 if s0%2==0 else 2
    assert 6*N <= 4*s0*s0 < 7*N
    assert all(r+1==v for _,r,v in check(s0,certify=True))
    chosen = None
    for s in range(s0,isqrt(7*N//4-1)+1,2):
        v = check(s)
        if any(z for z,_,_ in v) and all(r+1==rr for _,r,rr in v):
            chosen = (s,v)
            break
    assert chosen == (160647, [(1, 46, 47)] * 3)
    assert [(p,q) for p,q in probes if packet(160647,p)==0] == [(107099, 53549)]
    assert [(p,q) for p,q in probes if packet(160647**2,p)==0] == [(107099, 53549)]
    assert check(chosen[0],certify=True)==chosen[1]
    print("anchor",s0,check(s0),"erasure anchor",chosen,"cutoff",y,"dual masks",6)
    return chosen


def controls():
    by_depth = 0
    for p in primes_through(37):
        if p<=3:
            continue
        for s in range(3,30,2):
            for e in range(1,5):
                if 2*p**e <= s*s < 3*p**e:
                    for m in (s,s*s):
                        assert packet(m,p)==dense(s,p,e,m)
                        by_depth += 1
    assert by_depth>=20
    checks = odd_order = 0
    for p in primes_through(6000):
        if p%8!=3:
            continue
        q=max(factors(p-1,primes_through(isqrt(p)+1)))
        if q**5<=p**3 or pow(-2,(p-1)//q,p)==1:
            continue
        d=(p-1)//2
        while pow(-2,d,p)!=1:
            d=next(d//z for z in factors(d,primes_through(isqrt(d)+1))
                   if pow(-2,d//z,p)==1)
        b=d//q
        assert b%2==1 and gcd_control(b,q)
        for t in range(min(b,4)):
            for x in range(1,min(q,67)):
                s=(t+b*((x-t)*pow(b,-1,q)%q))%d
                ss=(t+b*((-x-t)*pow(b,-1,q)%q))%d
                assert (s*s-ss*ss)%d==0
                av,bv=packet(s,p),packet(ss,p)
                assert packet(s*s,p)==packet(ss*ss,p)
                if t==0:
                    assert av == -bv and av
                    odd_order += 1
                checks += 1
    # Odd-order is important: with the baseline -1 the reflection may preserve A.
    bad = [chi((1+pow(2,x,47))*pow(3,-1,47),47) for x in range(23)]
    assert pow(2,23,47)==1 and 47%8==7
    assert all(bad[x] and bad[x]==bad[-x%23] for x in range(23))
    beta=Fraction(991,1000)
    z=Fraction(11,100)/(beta-Fraction(3,5))
    assert Fraction(49,100)+2*(z-z*z/2+z**3/3) < Fraction(99,100)
    assert beta>Fraction(49,100)+Fraction(1,2)
    assert 1-Fraction(1,128)>beta
    assert Fraction(3,5)*(1-Fraction(4,25))-Fraction(1,2)==Fraction(1,250)
    print("dense packet controls",by_depth,"reflections",checks,"unit baseline",odd_order)


def gcd_control(a,b):
    return lcm(a,b)==a*b


if __name__=="__main__":
    print("Python",version.split()[0])
    anchor()
    controls()
