"""Recover full odd rational valuations and separate split places after the Q3 pair.
Run with python-flint==0.9.0, assertions enabled, after check_prime_q3_pair.cpp.
"""
from math import gcd, isqrt
from flint import nmod_poly

if not __debug__:
    raise RuntimeError("Run without -O")

CASES = {
    # generator, roots at 4n+1, number of lower gcds by odd order,
    # nonunit data p -> (x, first digit of pF/p), two rank probes, parent probe
    7537: (7, (125507416, 87045360), {1:242, 3:237, 157:631, 471:423},
           {}, (11,29), 1),
    14557: (2, (796978626, 123941603), {1:432, 3:450, 1213:1249, 3639:688},
            {4337987:(1720393,4273964), 26027917:(1839512,11605285)},
            (97,101), 3),
}


def prime(p):
    return p >= 2 and all(p%d for d in range(2, isqrt(p)+1))


def factors(n):
    out = []
    for d in range(2, isqrt(n)+1):
        if n%d == 0:
            out.append(d)
            while n%d == 0:
                n //= d
    if n > 1:
        out.append(n)
    return out


def max_power(n,p):
    z = p
    while z*p <= n:
        z *= p
    return z


def lower_digit(q,p,r):
    """pF_n(Teich(r)) mod p^2. Here p>q, p=1 mod q."""
    n = q*q
    assert p > q and p%q == 1 and 1 < r < p and pow(r,q,p) == 1
    t,d = divmod(n,p)
    x = pow(r,p,p*p)
    assert pow(x,p,p*p) == x and pow(x,q,p*p) == 1
    log = ((1-x-pow(1-x,p,p*p))%(p*p))//p
    R = D = 1
    Y = 0
    for j in range(1,d+1):
        R = R*r%p
        Y = (j*Y+D*R)%p
        D = j*D%p
    tail = Y*pow(D,-1,p)%p
    units = (sum(pow(r,j,p) for j in range(t))*log+pow(r,t,p)*tail)%p
    v = (p*(1+units)+sum(pow(x,j,p*p)*pow(j,-1,p*p) for j in range(1,t+1)))%(p*p)
    assert v%p == 0 and v != 0
    print("lower jet:",p,r,x,v//p,flush=True)
    return v//p


def low_sector(q,g,counts,expected):
    """All possible odd residue degree support with p<=q^2, on both layers."""
    n = q*q
    h = q-1
    while h%2 == 0:
        h //= 2
    for d in (n,q):
        # A contact requires f < t = floor(n / max_power(n,p)) <= p-1.
        # So an order jump to f>=q is excluded, also when p>q since then t<q.
        w = pow(g,(d//q)*((q-1)//h),d)
        assert pow(w,h,d) == 1 and len({pow(w,i,d) for i in range(h)}) == h
        cnt, hits = {}, {}
        for i in range(h):
            f = h//gcd(i,h)
            for p in range(pow(w,i,d),n//(f+1)+1,d):
                if not prime(p):
                    continue
                t = n//max_power(n,p)
                if t <= f:
                    continue
                assert t < p and d == q   # both samples: no upper candidate
                cnt[f] = cnt.get(f,0)+1
                A = nmod_poly([pow(j,-1,p) for j in range(1,t+1)],p)
                B = nmod_poly([1]*q,p)
                D = A.gcd(B)
                if D.degree() == 0:
                    continue
                assert f == D.degree() == 1 and int(D[1]) == 1
                r = (-int(D[0]))%p
                hits[p] = (r,lower_digit(q,p,r))
        print("conductor:",d,"generator:",w,"counts:",sorted(cnt.items()),"hits:",hits,flush=True)
        assert cnt == (counts if d == q else {})
        assert hits == (expected if d == q else {})


def sign(x,p):
    t = pow(x,(p-1)//2,p)
    assert t in (1,p-1)
    return 1 if t == 1 else -1


def band_rows(q,expected,probes):
    n = q*q
    B = 1
    for p in expected:
        B *= p
    rows = set()
    for p in probes:
        assert prime(p) and p>=5 and p!=q
        pe = max_power(n,p)
        assert 2*pe <= n < 3*pe
        R,W = (3*(pow(2,k,p)+1)%p for k in (q,n))
        row = (sign(R*B,p), sign(R*W,p))
        rows.add(row)
        print("Band 2:",q,p,pe,R,W,B%p,row)
    assert rows == {(-1,1),(-1,-1)}
    p = {7537:11,14557:419}[q]
    pe = max_power(n,p)
    assert prime(p) and 2*pe <= n < 3*pe and sign(3*(pow(2,n,p)+1),p) == -1


def split_signs(q,g,roots,parent_k):
    n = q*q
    p = 4*n+1
    assert prime(p)
    for d,k,sgn in ((q,parent_k,1), (n,{7537:4,14557:2}[q],-1)):
        E = [1]
        for ell in factors((d//q)*(q-1)):
            if ell == 2:
                continue
            v = pow(g,(d//q)*(q-1)//ell,d)
            assert v != 1 and pow(v,ell,d) == 1
            E += [e*v%d for e in E]
        vals = []
        for x in roots:
            w = 1
            for e in E:
                w = w*(1+sgn*pow(x,(n//d)*(k*e%d),p))%p
            vals.append(w)
        assert sign(vals[0]*vals[1],p) == -1
        print("split test:",q,d,k,E,vals)
    print("next split prime:",next(j*n+1 for j in range(6,100,2) if prime(j*n+1)))


for q,(g,roots,counts,expected,probes,k) in CASES.items():
    assert prime(q)
    low_sector(q,g,counts,expected)
    band_rows(q,expected,probes)
    split_signs(q,g,roots,k)
print("PASS")
