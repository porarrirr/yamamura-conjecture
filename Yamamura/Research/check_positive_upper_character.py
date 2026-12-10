#!/usr/bin/env python3
"""Exact lower signed ledger and selected upper norm certificates, FLINT 0.9.0."""
from argparse import ArgumentParser
from math import comb, isqrt
from time import monotonic

from flint import fmpz, fmpz_poly, nmod_poly


def sieve(n):
    a = bytearray(b'\x01') * (n + 1)
    a[:2] = b'\x00\x00'
    for p in range(2, isqrt(n) + 1):
        if a[p]:
            a[p*p::p] = b'\x00' * ((n - p*p)//p + 1)
    return a


def band(n, p):
    e, x = 0, 1
    while x*p <= n:
        e, x = e+1, x*p
    return e, n//x


def leg(a, p):
    b = pow(a, (p-1)//2, p)
    return -1 if b == p-1 else b


def odd_degree(p, tame_prime):
    # Odd order in F_r^*, hence also modulo every r^j.
    r = tame_prime
    u = r - 1
    while u % 2 == 0:
        u //= 2
    return pow(p, u, r) == 1


def cut_size(n, axis):
    while n % axis == 0:
        n //= axis
    return n


def v_p(z, p):
    assert z
    v = 0
    while z % p == 0:
        z, v = z//p, v+1
    return v


def geom(x, n, f):
    p = f.modulus()
    a, s = nmod_poly([1], p), nmod_poly([], p)
    for bit in bin(n)[2:]:
        s = ((1+a)*s) % f
        a = (a*a) % f
        if bit == "1":
            s, a = (s+a)%f, (a*x)%f
    return a, s


def raw_sign(n, axis, m):
    e, b = band(n, axis)
    if b == 1:
        return 1, e, b
    k = nmod_poly([b*pow(i, -1, axis) for i in range(1, b+1)], axis)
    _, s = geom(nmod_poly([0, 1], axis), m, k)
    sign = leg(int(k.resultant(s)), axis)
    assert sign
    return sign, e, b


def residual_support(p, b, m):
    k = nmod_poly([pow(i, -1, p) for i in range(1, b+1)], p)
    x = nmod_poly([0,1], p)
    # Method 1: X^m-1 reduced modulo the small band, remove identity.
    g = k.gcd(x.pow_mod(m, k)-1)
    if g.degree() and g(1) == 0:
        g //= x-1
    # Independent method 2: direct coefficient fold modulo the geometric sum.
    a = [0]*m
    for i in range(b):
        a[i % m] = (a[i % m]+pow(i+1, -1, p))%p
    K = nmod_poly([(c-a[-1]) % p for c in a[:-1]], p)
    h = K.gcd(nmod_poly([1]*m, p))
    assert h == g
    return tuple(map(int, g.coeffs())) if g.degree() else ()


def fold_normalized(n, m, p, k):
    """Reduce p^E F_n modulo (p^k, X^m-1) in denominator layers."""
    E, _ = band(n, p)
    a = [0]*m
    a[0] = p**E
    for v in range(max(0, E-k+1), E+1):
        scale, step, pp = p**(E-v), p**v, p**(k-E+v)
        for j in range(1, n//step+1):
            if j % p:
                a[(j*step) % m] += scale*pow(j, -1, pp)
    return [x % (p**k) for x in a]


def cyclo(d, p):
    return fmpz_poly([int(i % (d//p) == 0) for i in range(d-d//p+1)])


def ramified_depths(n, m, p):
    """Read the d-th norm valuations in the basis (zeta_d-1)^j."""
    out, d = [], p
    while d <= m:
        g = cyclo(d,p)
        f = d-d//p
        for k in (2,4,8,16,32):
            # First get the degree-<phi(d) integral remainder, then translate.
            A = fmpz_poly(fold_normalized(n,d,p,k)) % g
            a = list(map(int,A.coeffs()))
            b = [(sum(a[i]*comb(i,j) for i in range(j,len(a))))%(p**k)
                 for j in range(len(a))]
            weights = [j+f*v_p(z,p) for j,z in enumerate(b) if z]
            if weights:
                out.append(min(weights))
                break
        else:
            raise ArithmeticError(("ramified precision exceeded",n,m,p,d))
        d *= p
    assert d//p == m
    return out


def unramified_depth(n, m, p):
    g = fmpz_poly([1]*m)
    for k in (2,4,8,16,32):
        a = fold_normalized(n,m,p,k)
        P = fmpz_poly([(z-a[-1]) % (p**k) for z in a[:-1]])
        v = int(g.resultant(P) % (p**k))
        if v:
            return v_p(v,p), k, v
    raise ArithmeticError(("unramified precision exceeded",n,m,p))


def audit(s, q, r):
    n, m = s*s, cut_size(s*s,q)
    raw, e_q, b_q = raw_sign(n,q,m)
    h = nmod_poly([0]+[pow(i,-1,q) for i in range(1,b_q+1)],q)
    assert leg(int(nmod_poly([1]*m,q).resultant(h)),q) == raw
    rows, eligible = [], 0
    A = sieve(n//2)
    for p in range(3,len(A),2):
        if not A[p] or leg(p,q) != -1:
            continue
        e,b = band(n,p)
        if p == r:
            # All the tame prime-power roots collapse to 1 at r itself.
            if sum(pow(i,-1,p) for i in range(1,b+1))%p:
                continue
            vals = ramified_depths(n,m,p)
            # In the two actual ramified rows the scalar depth is 2.
            # Check the independent formula of #569 for every pure layer.
            scalar = fold_normalized(n,1,p,4)[0]
            assert v_p(scalar,p) == 2
            E0, _ = band(n//m,p)
            J = len(vals)
            phi = p-1
            for j,w in enumerate(vals,1):
                D = (p-1)*(E0+2*(J-j+1)-1)+1
                assert w == min(phi*2, (phi//(p-1))*D)
                phi *= p
            rows.append((p,e,b,(),sum(vals),tuple(vals)))
        elif odd_degree(p,r):
            eligible += 1
            if b > 1:
                g = residual_support(p,b,m)
                if g:
                    v,k,z = unramified_depth(n,m,p)
                    rows.append((p,e,b,g,v,(k,z)))
    upper = raw*(-1)**sum(row[4] for row in rows)
    print("lower audit:",s,q,m,(e_q,b_q),eligible,raw,upper,rows,flush=True)
    return raw, upper, [(p,v) for p,_,_,_,v,_ in rows]


def verify_named(s, q, r, p):
    n, m = s*s, cut_size(s*s,q)
    assert p>n and leg(p,q)==-1 and odd_degree(p,r)
    assert all(p%d for d in range(2,isqrt(p)+1))
    a=fold_normalized(n,m,p,1)
    f=nmod_poly(a,p)
    G=f.gcd(nmod_poly([1]*m,p))
    assert G.degree()==1
    y=(-int(G[0]))%p
    x=pow(y,p,p*p)
    assert y%p!=1 and pow(x,m,p*p)==1
    d=m
    while pow(y,d//r,p)==1:
        d//=r
    vv=0
    for i in range(n,0,-1):
        # Horner on X (not the folded vector).
        vv = (vv*x+pow(i,-1,p*p))%(p*p)
    vv=(vv*x+1)%(p*p)
    assert v_p(vv,p)==1
    zz=unramified_depth(n,m,p)
    assert zz[0]==1
    print("named upper witness (s,p,d,y,x,normalized value,resultant):",
          (s,p,d,y,x,vv,zz),flush=True)
    return d,y,x,vv


def exact_441_norm():
    n, m = 441,49
    a=[fmpz(0) for _ in range(m)]
    L=fmpz(1)
    S=sieve(n)
    for p in range(2,n+1):
        if S[p]:
            x=p
            while x*p<=n:
                x*=p
            L*=x
    a[0]=L
    for i in range(1,n+1):
        a[i%m]+=L//i
    P=fmpz_poly(a)
    whole=fmpz_poly([1]*m).resultant(P)
    separate=cyclo(7,7).resultant(P)*cyclo(49,7).resultant(P)
    assert whole==separate>0 and whole%3==1
    return whole


def cutoff_441(B):
    """Complete segmented sieve + batch gcd on the exact 30k-bit norm."""
    start=monotonic()
    N=exact_441_norm()
    A=sieve(isqrt(B))
    bases=[p for p in range(2,len(A)) if A[p]]
    residues=tuple(a for a in range(42) if a%2 and leg(a,3)==-1 and odd_degree(a,7))
    assert residues==(11,23,29)
    count=0
    found=[]
    for lo in range(442,B+1,1<<22):
        hi=min(B+1,lo+(1<<22))
        S=bytearray(b'\x01')*(hi-lo)
        for p in bases:
            if p*p>=hi:
                break
            i=max(p*p,-(-lo//p)*p)-lo
            if i<len(S):
                S[i::p]=b'\x00'*((len(S)-1-i)//p+1)
        for a in residues:
            ps=[]
            P=fmpz(1)
            for i in range((a-lo)%42,len(S),42):
                if S[i]:
                    p=i+lo
                    count+=1
                    ps.append(p)
                    P*=p
                    if len(ps)==4096:
                        g=N.gcd(P)
                        if g>1:
                            found.extend(x for x in ps if g%x==0)
                        ps=[]
                        P=fmpz(1)
            g=N.gcd(P)
            if g>1:
                found.extend(x for x in ps if g%x==0)
    rows=sorted((p,v_p(N,p)) for p in found)
    print("exact upper-prefix audit:", B,count,N.bit_length(),rows,round(monotonic()-start,3),flush=True)
    return rows


def strict3(s):
    n=s*s
    b=1<<(n.bit_length()-1)
    return 6*b<4*n<7*b


def main():
    parser=ArgumentParser()
    parser.add_argument("--cutoff",type=int,default=1_000_000_000)
    args=parser.parse_args()
    assert all(strict3(s) for s in (21,225,675))
    assert audit(21,3,7)==(1,1,[])
    assert audit(21,7,3)==(1,-1,[(103,1)])
    assert audit(225,3,5)==(1,1,[(11,2),(41,1),(101,1)])
    assert audit(225,5,3)==(1,-1,[(3,160),(103,1)])
    assert audit(675,3,5)==(1,1,[(11,2)])
    assert audit(675,5,3)==(1,1,[(3,1456),(163,1),(119557,1)])
    assert verify_named(21,3,7,491)[0]==49
    assert verify_named(225,3,5,265511)[0]==5
    assert verify_named(675,5,3,6423523)[0]==3
    assert unramified_depth(441,441,883)==(1,2,665782)
    assert 883%3==883%7==1
    if args.cutoff:
        rows=cutoff_441(args.cutoff)
        if 491<=args.cutoff<=1_000_000_000:
            assert rows==[(491,1)]


if __name__=="__main__":
    main()
