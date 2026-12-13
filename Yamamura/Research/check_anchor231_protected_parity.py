#!/usr/bin/env python3
"""Small residue replay for new protected odd-valuation rows at 231^2."""
from math import lcm
from flint import nmod_poly as F
from sympy import divisors, isprime, primerange, totient

N = 231**2
L = lcm(*range(1, N+1))
ROWS = {
     9: (7, 5, {3: 6}),
    11: (3, 2, {11: 10}),
    99: (7, 5, {}),
   121: (3, 2, {11: 110}),
  1089: (7, 3, {}),
}

def scale(p):
    e, pe = 0, 1
    while p*pe <= N:
        e, pe = e+1, p*pe
    return e, pe

def bands(p, d):
    _, pe = scale(p)
    b, unit = N//pe, (L//pe)%p
    c = [0]*d
    for k in range(1, b+1):
        c[(k*pe)%d] = (c[(k*pe)%d] + unit*pow(k,-1,p))%p
    return F(c,p)

def phi(d,p):
    X = F([0,1],p)
    done = {}
    for m in map(int,divisors(d)):
        G = X**m-1
        for k,V in done.items():
            if m%k == 0:
                G, R = divmod(G,V)
                assert not R
        done[m] = G
    return done[d]

def digit(p, root):
    e, pe = scale(p)
    modulus = p*p
    # All terms with strictly smaller p-part vanish mod p^2.
    a = pe
    for t in range(max(0,e-1),e+1):
        step = p**t
        x = pow(root,step,modulus)
        u = x
        for k in range(1,N//step+1):
            if k%p:
                a = (a + p**(e-t)*u*pow(k,-1,modulus))%modulus
            u = u*x%modulus
    return a%modulus

def direct_check(p, order, root, lift, divided_digit):
    assert isprime(p) and N%p != 0
    X = F([0,1],p)
    A = bands(p,N)
    g = A.gcd(X.pow_mod(N,A)-1)
    if g(1) == 0:
        g, r = divmod(g,X-1)
        assert not r
    assert g.degree() == 1 and g[0] == -root*g[1]
    assert next(k for k in divisors(N) if pow(root,int(k),p)==1) == order
    assert lift%p==root and pow(lift,N,p*p)==1
    assert digit(p,lift)==p*divided_digit

def scan_unlocated_through_degree():
    # An odd rational valuation at a good prime needs odd residue degree.
    # Check every prime in the ensuing explicit class, at any angle/depth.
    scout = (99, 121, 1089)
    counts = {d:0 for d in scout}
    for p in map(int,primerange(3,N+1)):
        if N%p==0:
            continue
        for d in scout:
            q=ROWS[d][0]
            deg=int(totient(d))
            odd=deg//(deg&-deg)
            if pow(p%q,(q-1)//2,q)!=q-1 or pow(p%d,odd,d)!=1:
                continue
            _,pe=scale(p)
            # Frobenius and multiplication by a unit preserve the zero set.
            c=[0]*d
            for k in range(1,N//pe+1):
                c[k%d]=(c[k%d]+pow(k,-1,p))%p
            assert F(c,p).gcd(phi(d,p)).degree()==0
            counts[d]+=1
    assert counts=={99:678,121:1366,1089:678}
    print("no marked contact through degree",counts,flush=True)

if __name__ == "__main__":
    assert 49152 < N < 57344
    for p,val in ((3,6),(7,17),(11,22)):
        assert digit(p,1)==val
    for d,(r,w,ram) in ROWS.items():
        assert all(k%2==0 for k in ram.values())
        assert all(m%r==0 for m in (17787,53361))
        vals = {}
        for p in (2,3,7,11,43):
            P = phi(d,p)
            V = bands(p,d)
            z = int(P.resultant(V))
            assert (z==0)==(p in ram)
            if p in ram:
                assert P == (F([0,1],p)-1)**ram[p]
                assert scale(p)[1] > ram[p]
            else:
                vals[p] = z
        z = vals[r]
        for p,k in ram.items():
            z = z*pow(pow(p,k,r),-1,r)%r
        assert z==w and pow(z,(r-1)//2,r)==r-1
        print("protected row",d,r,w,ram,flush=True)
    for p,d,root,lift,v in (
        (19,9,16,54,2),(73,9,2,2849,35),(15137,11,11803,72593718,6221)
    ):
        direct_check(p,d,root,lift,v)
        print("exact singleton",p,d,root,lift,v,flush=True)
    scan_unlocated_through_degree()
