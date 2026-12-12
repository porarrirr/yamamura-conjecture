#!/usr/bin/env python3
"""Exact quartic-word controls for the actual truncated harmonic stationary norms."""
from argparse import ArgumentParser
from functools import cache
from math import gcd, prod

from sympy import Poly, isprime, jacobi_symbol, primerange, primitive_root, symbols

X = symbols("X")
S = 3579
N = S*S
PAIR_REPS = (1, 2, 4)


def power_band(n, p):
    P = 1
    while P*p <= n:
        P *= p
    return P


def leading_coefficients(n, p):
    P = power_band(n, p)
    # Above degree, supply the original constant-one polynomial; below,
    # scaling by the largest power gives H_b(X^P). Its critical-root
    # set and norm equal H_b's because Frobenius permutes the roots.
    return [int(P == 1)] + [pow(k, -1, p) for k in range(1, n//P+1)]


def evaluate(cs, x, p):
    v = 0
    for c in reversed(cs):
        v = (v*x+c) % p
    return v


def normalized_precision_two(n, p, x):
    P = power_band(n, p)
    m = p*p
    t = pow(x, p, m)
    assert t % p == x and pow(t,n,m) == 1
    ans = P % m
    steps = [(P,1)] + ([(P//p,p)] if P != 1 else [])
    for step, mult in steps:
        for r in range(1, n//step+1):
            if r % p:
                ans += mult * pow(r,-1,m) * pow(t,r*step,m)
    return ans % m


def depth_one_or_unit(n, p, x):
    v = normalized_precision_two(n,p,x)
    assert v, (n,p,x,"precision needs extension")
    return (0, v % p) if v % p else (1,v//p)


def modular_xpow(n, H, p):
    a = Poly(X,X,modulus=p)
    u = Poly(1,X,modulus=p)
    while n:
        if n % 2:
            u = (u*a).rem(H)
        a = (a*a).rem(H)
        n //= 2
    return u


def bare_resultant(f, g, p):
    """Independent Euclidean resultant, including degree-swap signs."""
    if f.is_zero or g.is_zero:
        return 0
    R = 1
    while g.degree() > 0:
        m,n = f.degree(),g.degree()
        r = f.rem(g)
        if r.is_zero:
            return 0
        assert r.degree() <= m
        R = R * (-1)**(m*n % 2) * pow(int(g.LC()),m-r.degree(),p) % p
        f,g = g,r
    return R*pow(int(g.LC()),f.degree(),p) % p


@cache
def regular_norm(n,p,contacts=()):
    cs = leading_coefficients(n,p)
    H = Poly.from_list(cs[::-1],X,modulus=p)
    linear = Poly(X-1,X,modulus=p)
    C = linear * Poly(prod(X-x for x in contacts),X,modulus=p)
    W = (modular_xpow(n,H*C,p)-1).exquo(C).rem(H)
    assert H.gcd(W).degree() == 0
    assert all(evaluate(cs,x,p)==0 for x in contacts)
    # Tame separability and this coprimality prove the contact list is
    # COMPLETE, not merely a rational-root scan. H(X^P) is Frobenius.
    deg = n-1-len(contacts)
    assert deg % 2 == 0
    monic = H.monic()
    R = int(monic.resultant(W)) % p
    assert R == bare_resultant(monic,W,p)
    return pow(int(H.LC()),deg,p)*R % p


def explicit_order(z,d,p):
    return pow(z,d,p)==1 and all(pow(z,k,p)!=1 for k in range(1,d))


def phase_word(n,r,z,I,mode):
    """Natural signs use the same chosen primitive ninth and fourth roots."""
    assert explicit_order(z,9,r) and pow(I,2,r)==r-1
    cs=leading_coefficients(n,r)
    vals={a:evaluate(cs,pow(z,a,r),r) for a in range(1,9)}
    assert all(vals.values())
    logs={pow(I,k,r):k for k in range(4)}
    def val(a):
        x=vals[a%9]
        return x if mode==0 else x*vals[(3*mode*a)%9]%r
    reps=(1,2,3,4) if mode==0 else PAIR_REPS
    return [logs[pow(val(a)*pow(val(-a),-1,r)%r,(r-1)//4,r)] for a in reps]


def shared_odd_anchor():
    p,z=19,17
    M=1<<(N.bit_length()-1)
    assert 6*M<4*N<7*M and gcd(N,p)==1
    assert regular_norm(N,p,(7,17))==18
    assert depth_one_or_unit(N,p,7)==(1,4)
    assert depth_one_or_unit(N,p,17)==(1,18)
    assert 18*4*18%p==4 and jacobi_symbol(4,p)==1
    assert S%3==0 and S%9!=0 and pow(z,-3,p)==7
    def depth(a,sign):
        x = pow(z,a,p)
        return int(x==17) + int(pow(x,3*sign,p)==7)
    D = [[(depth(a,s)-depth(-a,s))%4 for a in PAIR_REPS] for s in (1,-1)]
    assert D == [[0,1,3],[2,3,1]]
    assert (depth(1,1),depth(-1,1),depth(1,-1),depth(-1,-1))==(1,1,2,0)
    print("source n=3579² p=19 paired orientations",D,"rational unit 4")

    observed=[]
    for r,zr,I,expect,sgn in [(27361,4134,24379,4003,-1),(30241,13955,15434,15842,1)]:
        assert isprime(r) and r%288==1 and gcd(N,r)==1
        assert [phase_word(N,r,zr,I,j) for j in (1,-1)]==D
        u=regular_norm(N,r)
        assert u==expect and jacobi_symbol(u,r)==sgn
        observed.append((r,sgn))
        print("partial mirror",r,"z",zr,"i",I,"full unit",u,"quadratic sign",sgn)
    r,zr,I=75169,64401,867
    assert isprime(r) and r%288==1 and gcd(N,r)==1
    assert phase_word(N,r,zr,I,0)==phase_word(N,27361,4134,24379,0)==[1,0,3,0]
    assert [phase_word(N,r,zr,I,j) for j in (1,-1)]==D
    assert regular_norm(N,r)==18940 and jacobi_symbol(18940,r)==1
    print("entire raw d=3,9 word exact at both",27361,r,"opposite rational signs, last unit",18940)
    return D,observed


def rank_basis_controls():
    # Rows are ordered by representatives 1,2,3,4; exponent 3 is
    # the lower packet. At four split primes the raw phase rows mod 2
    # span F_2^4, hence their determinant is a unit modulo 4.
    cases=[(577,335,553,[3,0,1,3]),(6337,2176,178,[2,3,1,3]),
           (8353,1952,2688,[0,1,2,2]),(13249,5994,928,[3,2,1,0])]
    pivots={}
    for r,z,I,row in cases:
        assert isprime(r) and r%288==1
        assert phase_word(N,r,z,I,0)==row
        bits=sum((v%2)<<j for j,v in enumerate(row))
        while bits:
            j=bits.bit_length()-1
            if j not in pivots:
                pivots[j]=bits
                break
            bits^=pivots[j]
    assert len(pivots)==4
    top = phase_word(N,27361,4134,24379,0)
    other = phase_word(N,30241,13955,15434,0)
    assert top==[1,0,3,0] and other==[(x+2)%4 for x in top]
    assert [x%2 for x in top]==[x%2 for x in other]
    # A scalar class D² has exponent at most two. In a *free* C4^4
    # any such class is twice another element, so would have identical
    # evaluations at these two mirrors, contrary to their scalar signs.
    print("raw Kummer independence: rank 4, same raw reduction mod 2, opposite scalar signs")


def packet_kummer_controls():
    # The first four coordinates are the reductions of all raw phases
    # modulo two (1,2,3,4). The last six are the rational signs of the
    # omitted conductor norms, in increasing prime-power-bigrading.
    cases=[
        (110017,82465,24788,"1000010100"),
        (110881,13629,109828,"1101100111"),
        (113761,98552,100333,"1001101010"),
        (114913,29243,758,"1101011101"),
        (115201,88942,33430,"0011000001"),
        (115777,5295,18037,"0100000001"),
        (116929,48192,43267,"1001000111"),
        (118081,64650,38488,"1010110111"),
        (118369,4927,91432,"1011100010"),
        (123553,31540,78208,"1101000100"),
    ]
    q=1193
    assert isprime(q) and N==(3*q)**2
    orders=[(i,j) for j in range(3) for i in range(3) if i+j]
    pivots={}
    for r,z,I,bits in cases:
        assert isprime(r) and r%288==1 and N%r!=0
        cs=leading_coefficients(N,r)
        H=Poly.from_list(cs[::-1],X,modulus=r)
        B=H*Poly(X-1,X,modulus=r)
        linear=Poly(X-1,X,modulus=r)
        base=H.monic()
        signs={(0,0):0}
        for i,j in orders:
            d=3**i*q**j
            W=(modular_xpow(d,B,r)-1).exquo(linear).rem(H)
            R=int(base.resultant(W))%r
            assert R==bare_resultant(base,W,r)!=0
            normalized=pow(int(H.LC()),d-1,r)*R%r
            signs[i,j]=int(jacobi_symbol(normalized,r)==-1)
        packet=[signs[i,j]^signs.get((i-1,j),0)^signs.get((i,j-1),0)^signs.get((i-1,j-1),0)
                for i,j in orders]
        raw=[v%2 for v in phase_word(N,r,z,I,0)]
        assert packet[:2]==[raw[2],(raw[0]+raw[1]+raw[3])%2]
        assert sum(packet)%2==signs[2,2]
        vec=[*raw,*packet[2:]]
        assert vec==list(map(int,bits)), (r,vec,bits)
        mask=sum(v<<i for i,v in enumerate(vec))
        while mask:
            j=mask.bit_length()-1
            if j not in pivots:
                pivots[j]=mask
                break
            mask^=pivots[j]
    assert len(pivots)==10
    print("packet Kummer rank",len(pivots),"on four raw reductions plus six omitted scalar classes")


def scan_partial(D, expected):
    """Replay smallest matching prime of each scalar sign up to 30241."""
    first={}
    considered=0
    for r0 in primerange(2,30242):
        r=int(r0)
        if r % 288 != 1 or N % r == 0:
            continue
        considered+=1
        g=int(primitive_root(r))
        z0=pow(g,(r-1)//9,r)
        I0=pow(g,(r-1)//4,r)
        cs=leading_coefficients(N,r)
        if any(evaluate(cs,pow(z0,a,r),r)==0 for a in range(1,9)):
            continue
        good=any([phase_word(N,r,pow(z0,k,r),I,j) for j in (1,-1)]==D
                 for k in (1,2,4,5,7,8) for I in (I0,r-I0))
        if good:
            H=Poly.from_list(cs[::-1],X,modulus=r)
            Dfull=H.gcd(modular_xpow(N,H,r)-1)
            # X=1 is not in the stationary algebra.
            if Dfull.degree()>0 and Dfull != Poly(X-1,X,modulus=r):
                continue
            u=regular_norm(N,r)
            first.setdefault(int(jacobi_symbol(u,r)),r)
    assert first=={s:r for r,s in expected}
    assert considered==35
    print("finite partial search",considered,first)
    full={}
    raw_count=0
    for r0 in primerange(2,75170):
        r=int(r0)
        if r % 288 != 1 or N % r == 0:
            continue
        raw_count+=1
        g=int(primitive_root(r))
        z0=pow(g,(r-1)//9,r)
        I0=pow(g,(r-1)//4,r)
        cs=leading_coefficients(N,r)
        if any(evaluate(cs,pow(z0,a,r),r)==0 for a in range(1,9)):
            continue
        good=any(phase_word(N,r,pow(z0,k,r),I,0)==[1,0,3,0]
                 for k in (1,2,4,5,7,8) for I in (I0,r-I0))
        if good:
            H=Poly.from_list(cs[::-1],X,modulus=r)
            Dfull=H.gcd(modular_xpow(N,H,r)-1)
            if Dfull.degree()>0 and Dfull != Poly(X-1,X,modulus=r):
                continue
            R=regular_norm(N,r)
            full.setdefault(int(jacobi_symbol(R,r)),r)
    assert raw_count==78 and full=={-1:27361,1:75169}
    print("finite raw-order-3-and-9 search",raw_count,full)


def full_mirror_controls():
    n=9
    rows=[]
    for p,z,idx in [(1531,276,7),(3137311,1957322,6)]:
        assert isprime(p) and explicit_order(z,9,p)
        full=[depth_one_or_unit(n,p,pow(z,a,p))[0] for a in range(1,9)]
        assert full == [int(a==idx) for a in range(1,9)]
        rows.append([(full[a-1]-full[8-a])%4 for a in (1,2,3,4)])
    assert rows==[[0,3,0,0],[0,0,3,0]]
    rows.append([(a+b)%4 for a,b in zip(*rows)])
    for D,(r,z,I,expect,sgn) in zip(rows,[(2593,769,1675,109,-1),
                                        (32257,1350,1448,16898,-1),
                                        (19009,2054,7463,18713,1)]):
        assert isprime(r) and r%288==1 and explicit_order(z,9,r)
        assert phase_word(n,r,z,I,0)==D
        # Full set is split: check via a product of the 8 direct values,
        # and compare to the independent resultant implementation.
        cs=leading_coefficients(n,r)
        u=prod(evaluate(cs,pow(z,j,r),r) for j in range(1,9))%r
        assert u==regular_norm(n,r)==expect
        assert jacobi_symbol(u,r)==sgn==(-1)**sum(D)
        print("full mirror n=9",r,D,"unit",u,"quadratic sign",sgn)


def main():
    parser=ArgumentParser()
    parser.add_argument("--scan",action="store_true")
    args=parser.parse_args()
    D,obs=shared_odd_anchor()
    full_mirror_controls()
    rank_basis_controls()
    packet_kummer_controls()
    if args.scan:
        scan_partial(D,obs)


if __name__=="__main__":
    main()
