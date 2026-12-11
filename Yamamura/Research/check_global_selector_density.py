#!/usr/bin/env python3
"""Exact rational margins and finite resonances for the 7/11/23 selector.

The only input table not reconstructed here is the verified active
11-band count from PR #578, pinned in the strategy note. Standard library.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction as F
from functools import lru_cache
import subprocess
from itertools import combinations
from math import gcd, isqrt

DET = (7, 11, 23)
T = 131072
SCALE = 10**30
# period, negative classes, number of reduced classes
ELEVEN = {2:(5,2,4), 3:(5,2,4), 6:(80525,32200,64400),
          7:(1330,144,432), 8:(9743585,3802064,7613424),
          9:(885780,92736,186624)}


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def sub(a, b):
    return a[0]-b[1], a[1]-b[0]


def mul(a, b):
    assert min(a+b) >= 0
    return a[0]*b[0], a[1]*b[1]


def div(a, b):
    assert a[0] >= 0 and b[0] > 0
    return a[0]/b[1], a[1]/b[0]


def fixed(x):
    return F(x), F(x)


def tinylog(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    lo = 2*sum((z**(2*i+1)/(2*i+1) for i in range(42)), F(0))
    tail = 2*z**85 / (85*(1-z*z))
    return lo, lo+tail


LN2 = tinylog(F(2))


@lru_cache(None)
def logint(x):
    x = F(x)
    assert x >= 1
    e = 0
    while x > 2:
        x /= 2
        e += 1
    return add(tinylog(x), mul(fixed(e), LN2))


def sqrtint(x):
    x = F(x)
    a = isqrt(x.numerator*SCALE**2//x.denominator)
    return F(a,SCALE), F(a+1,SCALE)


def modmul(u, v, k, p):
    s = [0]*(2*len(k)-1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            s[i+j] += a*b
    for i in range(len(s)-1, len(k)-1, -1):
        for j, a in enumerate(k):
            s[i-len(k)+j] -= a*s[i]
    return tuple(a%p for a in s[:len(k)])


def modpow(x, n, k, p):
    acc = (1,)+(0,)*(len(k)-1)
    while n:
        if n & 1:
            acc = modmul(acc,x,k,p)
        x = modmul(x,x,k,p)
        n >>= 1
    return acc


def table7():
    out = {}
    for b, period, k in [(3,48,(3,-2)), (5,2400,(-2,-1,-3,3))]:
        d = len(k)
        x = (0,1)+(0,)*(d-2)
        one = (1,)+(0,)*(d-1)
        zeros = (0,)*d
        assert modpow(x, period, k, 7) == one
        s, w, samples = zeros, one, [zeros]
        for _ in range(period):
            s = tuple((a+b)%7 for a,b in zip(s,w))
            samples.append(s)
            w = modmul(w,x,k,7)
        assert s == zeros  # periodic geometric sums, including m=0
        roots = [q for q in range(period) if gcd(q,period) == 1]
        neg = 0
        for q in roots:
            r = modpow(samples[q*q%period], (7**d-1)//2, k, 7)
            assert r in (one,(6,)+(0,)*(d-1))
            neg += r[0] == 6
        assert 2*neg == len(roots)
        assert period % 11
        out[b] = F(neg,len(roots))
        print(f"7 band {b}: {neg}/{len(roots)} reduced classes")
    return out


def table23():
    assert pow(-2,22,23)==1 and pow(-2,11,23)!=1 and pow(-2,2,23)!=1
    negative = []
    for q in range(1,22,2):
        if q==11:
            continue
        v = sum(pow(-2,j,23) for j in range(q*q%22))%23
        chi = pow(v,11,23)
        assert chi in (1,22)
        if chi==22:
            negative.append(q%11)
    assert sorted(negative)==[2,3,4,7,8,9]
    print("23 band 2: 6/10 reduced classes")
    return {2:F(3,5)}


def rotation_no_resonances():
    base = {}
    for p in DET:
        lo, hi = div(LN2, logint(p))
        L = int(lo*SCALE)
        assert F(L,SCALE) <= lo <= hi < F(L+1,SCALE)
        base[p] = L
    right = {}
    for p in DET[1:]:
        L = base[p]
        right[p] = sorted([a*L%SCALE for a in range(1,T)] +
                          [(-a)*L%SCALE for a in range(1,T)])
    for p,q in combinations(DET,2):
        anchor = right[q]
        ext = [anchor[-1]-SCALE]+anchor+[anchor[0]+SCALE]
        gap = SCALE
        for a in range(1,T):
            r = a*base[p]%SCALE
            j = bisect_left(ext,r)
            gap = min(gap, ext[j]-r, r-ext[j-1])
        assert gap > 2*(T-1)
        print(f"pair {p},{q}: minimum scaled circular separation {gap}; "
              f"required > {2*(T-1)}")


def density():
    R = {7:table7(), 11:{b:F(neg,n) for b,(period,neg,n) in ELEVEN.items()},
         23:table23()}
    assert all(period%11 for period,_,_ in ELEVEN.values())
    widths = {p:{b:div(logint(F(b+1,b)),logint(p)) for b in R[p]} for p in DET}
    E = div(add(logint(T),fixed(F(1,2))),fixed(T))
    mean, pair = fixed(0), fixed(0)
    for p in DET:
        for b,share in R[p].items():
            mean = add(mean,mul(fixed(share),widths[p][b]))
    for p,q in combinations(DET,2):
        for b,sp in R[p].items():
            for c,sq in R[q].items():
                share = sp*sq if q==23 else min(sp,sq)
                term = add(mul(widths[p][b],widths[q][c]),mul(fixed(2),E))
                pair = add(pair,mul(fixed(share),term))
    union = sub(mean,pair)
    delta = sub(sqrtint(F(7,4)),sqrtint(F(3,2)))
    # Mathlib's Real.pi_gt_d6 suffices for the conservative loss bound.
    pi_sq_lo = F(3141592,1000000)**2
    budget = div(fixed(F(7,4)**2),
                 mul(fixed(9*pi_sq_lo*F(3,2)),mul(sqrtint(F(3,2)),delta)))
    weighted_budget = div(fixed(F(7,4)**2),
                         mul(fixed(9*pi_sq_lo*F(3,2)**2),
                             mul(fixed(F(1,2)),logint(F(7,6)))))
    active = fixed(0)
    for p,x in [(7,F(98,45)),(11,F(245,54)),(23,F(7,4))]:
        active = add(active,div(logint(x),logint(p)))
    assert union[0] > F(35199,100000)
    assert budget[1] < F(19125,100000)
    assert active[1] < F(120912,100000)
    assert weighted_budget[1] < F(19881,100000)
    fifth_bound = union[0]-budget[1]*active[1]
    weighted_fifth = union[0]-weighted_budget[1]*active[1]
    assert union[0] > F(35,100) and fifth_bound > F(12,100)
    assert weighted_fifth > F(11,100)
    print(f"joint selector lower bound > {float(union[0]):.10f}; "
          f"fifth-root witness lower bound > {float(fifth_bound):.10f}; "
          f"weighted fifth-root lower bound > {float(weighted_fifth):.10f}")


def prime_trial(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))


def safe_rows():
    periods = [48,2400]+[x[0] for x in ELEVEN.values()]
    rows = {}
    for r in range(11,15001,2):
        p = 2*r+1
        if not prime_trial(r) or not prime_trial(p):
            continue
        if any(m % r == 0 for m in periods):
            continue
        # Work modulo 2r even if the geometric period is smaller.
        g, w = [0]*(2*r), 1
        for m in range(1,2*r):
            g[m] = (g[m-1]+w)%p
            w = -2*w%p
        negative = 0
        for a in range(1,r):
            q = a if a&1 else a+r
            chi = pow(g[q*q%(2*r)],r,p)
            assert chi in (1,p-1)  # period has no zero on these square classes
            negative += chi == p-1
        if negative:
            rows[p] = {2:F(negative,r-1)}
            if len(rows) == 150:
                break
    assert len(rows) == 150 and max(rows) == 14207
    return rows


def folded_gap_reference(floors, scale, M):
    # Deliberately quadratic reference to test the folded/sorted executable.
    best = scale
    for a,b in combinations(floors,2):
        for h in range(1,M):
            for j in range(1,M):
                for sign in (-1,1):
                    r = (h*a + sign*j*b)%scale
                    best = min(best,r,scale-r)
    return best


def folded_rotation_check(primes, binary):
    rotations = {}
    for p in primes:
        lo, hi = div(LN2, logint(p))
        a = int(lo*SCALE)
        assert F(a,SCALE) <= lo <= hi < F(a+1,SCALE)
        rotations[p] = a

    def run(floors, scale, M):
        data = f"{scale} {M} {len(floors)}\n" + "\n".join(map(str,floors)) + "\n"
        r = subprocess.run([binary], input=data, text=True, capture_output=True)
        return r.returncode, int(r.stdout.strip())

    for floors,M in [([31,83,119],5),([51,51,71],5),([17,87,399],9)]:
        code,gap = run(floors,1009,M)
        assert gap == folded_gap_reference(floors,1009,M)
        assert (code == 0) == (gap > 2*(M-1))
    floors = list(rotations.values())
    code,gap = run(floors,SCALE,T)
    assert code == 0 and gap > 2*(T-1)
    print(f"{len(floors)}-detector exact folded separation {gap}; "
          f"required > {2*(T-1)}")


def rounded(a, Q=10**20):
    return F(a[0]*Q//1,Q), F(-(-a[1]*Q//1),Q)


def majority(binary):
    rows = {7:table7(), 11:{b:F(neg,n) for b,(_,neg,n) in ELEVEN.items()}}
    rows.update(safe_rows())
    folded_rotation_check(tuple(rows),binary)
    E = rounded(div(add(logint(T),fixed(F(1,2))),fixed(T)))
    widths = {p:{b:rounded(div(logint(F(b+1,b)),logint(p))) for b in rows[p]}
              for p in rows}
    odd_rows = {7:{3:F(8,24),5:F(320,1200)},
                11:{b:F(neg,period//(2 if period%2==0 else 1))
                    for b,(period,neg,_) in ELEVEN.items()}}
    for p in rows.keys() - {7,11}:
        r = (p-1)//2
        odd_rows[p] = {2:rows[p][2]*F(r-1,r)}
    for odd in (False,True):
        mode = odd_rows if odd else rows
        mass, raw, w = fixed(0), fixed(0), fixed(0)
        for p in mode:
            for b,r in mode[p].items():
                single = r*F(p-1,p) if odd else r
                mass = add(mass,rounded(mul(fixed(single),widths[p][b])))
                raw = add(raw,rounded(mul(fixed(r),widths[p][b])))
                w = add(w,rounded(fixed(r)))
        special = fixed(0)
        for b,r in mode[7].items():
            for c,s in mode[11].items():
                u = add(mul(widths[7][b],widths[11][c]),mul(fixed(2),E))
                special = add(special,rounded(mul(fixed(min(r,s)),u)))
        second = add(add(mass,mul(raw,raw)),
                     add(mul(fixed(2),special),mul(fixed(2),mul(E,mul(w,w)))))
        lambda_ = F(18,100)
        majority_bound = 2*lambda_*mass[0] - lambda_**2*second[1]
        if odd:
            assert mass[0] > F(40636,10000) and second[1] < F(22068,1000)
            assert majority_bound > F(74,100)
        else:
            assert mass[0] > F(4223,1000) and second[1] < F(2335,100)
            assert majority_bound > F(76,100)
        label = "all odd roots" if odd else "prime roots"
        print(f"{label}: 152-detector mean > {float(mass[0]):.9f}, "
              f"second moment < {float(second[1]):.9f}, "
              f"global selector lower bound > {float(majority_bound):.9f}")


def exact_resultant(a, b, p):
    """Independent full-polynomial Euclidean determinant over F_p."""
    out = 1
    a, b = a[:], b[:]
    while True:
        if not b:
            return 0
        m,n = len(a)-1,len(b)-1
        if n == 0:
            return out * pow(b[0],m,p)%p
        if m*n%2:
            out = -out
        inv = pow(b[-1],-1,p)
        r = a[:]
        support = [(i,x) for i,x in enumerate(b) if x]
        while len(r)>=len(b):
            lead = r[-1]*inv%p
            delta = len(r)-len(b)
            for i,x in support:
                r[i+delta] = (r[i+delta]-lead*x)%p
            while r and not r[-1]:
                r.pop()
        if not r:
            return 0
        out = out*pow(b[-1],m-(len(r)-1),p)%p
        a,b=b,r


def direct_controls():
    rows = [(7,23),(21,167),(29,347),(41,563),(41,587),
            (57,1187),(57,1283),(57,1307),(57,1367)]
    for s,p in rows:
        n=s*s
        X=1<<(n.bit_length()-1)
        assert 6*X<4*n<7*X and n%p
        f=1
        while f*p<=n:
            f*=p
        assert f>1 and n//f==2
        a=[0]*(2*f+1)
        for j in range(1,n+1):
            if j%f==0:
                a[j]=pow(j//f,-1,p)
        residue = exact_resultant([1]*n,a,p)
        assert pow(residue,(p-1)//2,p)==p-1
    print(f"{len(rows)} full normalized Q3 resultant controls, including composite roots")

def main():
    ap = ArgumentParser(__doc__)
    ap.add_argument("--resonance-binary", help="built C++ checker, enables 152-detector replay")
    args = ap.parse_args()
    rotation_no_resonances()
    density()
    direct_controls()
    if args.resonance_binary:
        majority(args.resonance_binary)


if __name__ == "__main__":
    main()
