"""Exact independent-band controls; Python 3.12 standard library."""
from itertools import product
from math import gcd, isqrt, lcm
from random import Random


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def lead(n, p):
    y, e = 1, 0
    while y*p <= n:
        y, e = y*p, e+1
    return n//y, e


def wanted(n):
    rows = [(p, lead(n,p)[0]) for p in range(3, Y+1, 2) if prime(p)]
    return [(p,b) for p,b in rows if p <= B or p <= Z and b <= J or b in (2,3)]


def order(p):
    x = -2 % p
    d = 1
    y = x
    while y != 1:
        y = y*x % p
        d += 1
    return d


B, Z, J, Y = 11, 47, 5, 151
k = 4096
w = 2**k
n0 = 8*w//5
U = wanted(n0)
M = 4
for p,b in U:
    if p > Z:
        M = lcm(M, p*p-1)
    else:
        M = lcm(M, p, p-1, *(p**h-1 for h in range(1,b)))
family = (1069, 4909, 10061, 28229, 39829, 43133, 44909, 46757)
paired = (1187, 4787, 18443, 28219)
levels = [(i,j) for i in range(3) for j in range(3) if i+j]
rng = Random(914)


def sign(p, x):
    c = pow(x, (p-1)//2, p)
    assert c == 1 or c == p-1
    return int(c != 1)


def by_mobius(p, q, r):
    raw = {(i,j):sign(p,1-pow(-2,q**i*r**j,p)) for i in range(3) for j in range(3)}
    bits = [(raw[i,j] ^ raw.get((i-1,j),0) ^
             raw.get((i,j-1),0) ^ raw.get((i-1,j-1),0)) for i,j in levels]
    return sum(b<<i for i,b in enumerate(bits))


def insert(row, basis):
    for pivot in sorted(basis, reverse=True):
        if row & (1<<pivot):
            row ^= basis[pivot]
    if not row:
        return False
    basis[row.bit_length()-1] = row
    return True


def crt(a, m, b, d):
    return a + m * ((b-a)*pow(m, -1, d) % d)


Q = 2**550*M
q0 = r0 = 1
basis = {}
rows = {}
for p in family+paired:
    v = 4 if p in family else 1
    assert prime(p) and p%8 == (5 if v==4 else 3)
    d = order(p)//v
    assert d > 1 and gcd(d,Q)==1 and order(p)==v*d
    for _ in range(1000):
        a, b = rng.randrange(1,d), rng.randrange(1,d) if v==4 else 1
        if gcd(a*b,d)!=1:
            continue
        aa,bb = crt(1,4,a,d),crt(1,4,b,d)
        w0 = by_mobius(p,aa,bb)
        if v==4:
            if not insert(w0, basis):
                continue
        else:
            i = levels.index((1,0))
            j = levels.index((2,0))
            tg = paired.index(p)
            if w0 != ((tg%2)<<i) + ((tg//2)<<j):
                continue
        q0 = crt(q0,Q,a,d)
        r0 = crt(r0,Q,b,d)
        Q *= d
        rows[p] = w0
        break
    else:
        raise RuntimeError(p)
assert len(basis)==8 and Q.bit_length()<830
print('basis',len(basis),'modulus bits',Q.bit_length(),'rows',list(rows.values()))
def at_target(residue, target, steps):
    return residue+(1+(target-residue)//Q+steps)*Q


q=at_target(q0,2**1024,29)
r=at_target(r0,isqrt(n0)//2**1024,112)
for v in (q,r):
    assert v>max(paired+family) and v<2**1100 and (v-1)%(2**550*M)==0
    assert pow(157,(v-1)//2,v)==v-1  # Every prime divisor ≡ 1 mod 2^550.
assert q<r
m=q*r
n=m*m
assert 6*w<4*n<7*w
assert wanted(n)==U
assert all(lead(n0,p)==lead(n,p) for p in range(3,Y+1,2) if prime(p))
for p,b in U:
    for v in (q,r):
        assert (v-1)%(p-1)==0
        if p<=Z:
            assert v%p==1
            assert all((v-1)%(p**f-1)==0 for f in range(1,b))
        else:
            assert b in (2,3) and (v-1)%(p*p-1)==0 and p not in (3,11)
    if b==2:assert pow(2,n,p)==2
assert gcd(n,6)==1 and n//2**(k-2)==6
actual_basis = {}
for p in rows:
    b,e=lead(n,p)
    assert b==2 and 225*p**e<100*n<275*p**e
    values={(0,0):(-3)%p}
    mask=0
    for h,(i,j) in enumerate(levels):
        z=(pow(-2,q**i*r**j,p)-1)%p
        assert z
        for ii in range(i+1):
            for jj in range(j+1):
                if (ii,jj)!=(i,j):
                    z=z*pow(values[ii,jj],-1,p)%p
        values[i,j]=z
        mask+=sign(p,z)<<h
    assert mask==rows[p] and mask==by_mobius(p,q,r)
    assert mask.bit_count()%2==sign(p,3*(1+pow(2,n,p)))
    if p in family:
        assert insert(mask,actual_basis)
print('digits',len(str(m)),'dyadic',k,'silent',U)
print('rank',len(actual_basis),'paired',[(p,rows[p]) for p in paired])
# Invertible affine Möbius transformation: absolute Fourier biases are
# identical for the raw nonconstant columns and the actual layer columns.
for p in family[:3]:
    period=order(p)
    d=period//4
    f=[sign(p,1-pow(-2,t,p)) if t%2 else None for t in range(period)]
    stats=[]
    for orient1,orient2 in product((1,3),repeat=2):
        def tuples(orientation):
            for a in range(orientation,period,4):
                if gcd(a,d)==1:
                    yield (1,a,a*a%period)
        counts=[0]*256
        for u,v in product(tuples(orient1),tuples(orient2)):
            word=sum(f[u[i]*v[j]%period]<<h for h,(i,j) in enumerate(levels))
            counts[word]+=1
        occupied=sum(c>0 for c in counts)
        for bit in range(8):
            for i in range(256):
                if not i&(1<<bit):
                    j=i|(1<<bit)
                    counts[i],counts[j]=counts[i]+counts[j],counts[i]-counts[j]
        tot=counts[0]
        least=(tot-max(map(abs,counts[1:])))//2
        assert least>0
        stats.append((occupied,least,tot))
    print('orientations',p,stats)
for mask in range(1,256):
    assert any((mask&rows[p]).bit_count()%2 for p in family)
