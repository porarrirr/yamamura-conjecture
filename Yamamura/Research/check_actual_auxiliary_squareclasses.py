import math
import sympy as sp

X = sp.Symbol('x')

def rank2(rows):
    pivots = {}
    for v in rows:
        while v:
            k = v.bit_length() - 1
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    return len(pivots)

def gcd_basis(values):
    B = {}
    def add(a, v):
        if a > 1:
            B[a] = B.get(a, 0) ^ v
    for i, a in enumerate(values):
        add(a, 1 << i)
    while True:
        hit = next(((a,b,math.gcd(a,b)) for i,a in enumerate(B)
                    for b in list(B)[i+1:] if math.gcd(a,b)>1), None)
        if hit is None:
            break
        a,b,g = hit
        u,v = B.pop(a),B.pop(b)
        add(g,u^v); add(a//g,u); add(b//g,v)
    return [(a,v) for a,v in B.items() if math.isqrt(a)**2 != a]

def setup(n):
    L = math.lcm(*range(1,n+1))
    return [L]+[L//k for k in range(1,n+1)], sp.divisors(n)[1:]

def exact_norms(n):
    a,ds = setup(n)
    A = sp.Poly.from_list(a[::-1],X)
    return [int(sp.Poly(sp.cyclotomic_poly(d,X),X).resultant(A)) for d in ds]

def modular_norms(n,p):
    a,ds = setup(n)
    A = sp.Poly.from_list([c%p for c in a[::-1]],X,modulus=p)
    out = []
    for d in ds:
        C = sp.Poly(sp.cyclotomic_poly(d,X),X,modulus=p)
        out.append(int(C.resultant(A.rem(C)))%p)
    return out

def sign(a,p):
    r = pow(a%p,(p-1)//2,p)
    return -1 if r==p-1 else r

def split_norms(n,p,w):
    a,ds = setup(n)
    assert pow(w,n,p)==1 and all(pow(w,n//q,p)!=1 for q in sp.factorint(n))
    mod = p*p
    vals = dict.fromkeys(ds,1)
    zeros=[]
    for j in range(1,n):
        z=pow(w,j,p); d=n//math.gcd(n,j); t=0
        for c in reversed(a):
            t=(t*z+c)%mod
        if t%p==0:
            zeros.append((j,z,d,t//p))
        vals[d]=vals[d]*(t%p)%p
    return list(vals.values()),zeros

def main():
    for n,ps in [(25,[11,251,4051]),(49,[43,4363953127297])]:
        C=(2**n+1)//3
        assert math.prod(ps)==C and all(sp.isprime(p) for p in ps)
        R=exact_norms(n); B=gcd_basis(R)
        assert rank2([v for _,v in B])==2 and math.gcd(*R)==1
        assert math.gcd(math.prod(R),C)==(11 if n==25 else 1)
        rows=[]
        for p in ps:
            z=modular_norms(n,p)
            assert z==[r%p for r in R]
            row=0
            for i,r in enumerate(R):
                e=0
                while r%p==0:
                    e+=1; r//=p
                if e%2: rows.append(1<<i) # in these cases only one singular factor
                if sign(r,p)==-1: row|=1<<i
            rows.append(row)
        assert rank2(rows)==(2 if n==25 else 1)
    p=4363953127297
    assert modular_norms(49,p)==[1175167664548,4173659338783]
    assert [sign(x,p) for x in modular_norms(49,p)]==[-1,1]
    n=441
    checks={3529:[1]*8,5419:[1,1,-1,1,1,-1,1,1],748819:[1,1,-1,-1,1,1,1,1]}
    for p,expected in checks.items():
        assert sp.isprime(p) and (2**n+1)%(p*p)!=0 and (2**n+1)%p==0
        R=modular_norms(n,p)
        assert [sign(a,p) for a in R]==expected
        if (p-1)%n==0:
            w=pow(int(sp.primitive_root(p)),(p-1)//n,p)
            assert split_norms(n,p,w)[0]==R
    assert sp.n_order(2,3529)==882
    p=883; assert sp.isprime(p) and sp.n_order(2,p)==882 and (2**n+1)%(p*p)!=0
    R,Z=split_norms(n,p,-2%p)
    assert R==modular_norms(n,p) and Z==[(404,780,441,858)]
    # Overlapping synthetic bases: rank cannot be inferred from separate nonsquareness.
    assert rank2([v for _,v in gcd_basis([6,10,15])])==2
    assert rank2([v for _,v in gcd_basis([12,18,50])])==2
    print('PASS: two exact norm pairs, eight auxiliary-prime signatures, split norm and valuation controls, gcd-free rank')

if __name__=='__main__':
    main()
