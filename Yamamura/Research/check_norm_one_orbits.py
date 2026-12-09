from functools import lru_cache
from itertools import combinations
from math import gcd, prod
import sympy as s
x = s.symbols('x')

@lru_cache(None)
def prove_prime(p):
    if p == 2:
        return
    assert p > 2 and p % 2
    F = 1
    for q, e in s.factorint(p-1, limit=100000).items():
        q = int(q)
        if not s.isprime(q):
            continue
        prove_prime(q)
        F *= q**e
        assert any(pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1 for a in range(2,1000))
    assert (p-1)%F == 0 and F*F > p

def factors(a):
    fs = {int(q):int(e) for q,e in s.factorint(a, limit=100000).items()}
    assert prod(q**e for q,e in fs.items()) == a
    for q in fs:
        prove_prime(q)
    return fs

def certificate(m,f):
    d = m-1
    total = (-1)**d*m
    k,t = (f,1) if f<=d-f else (d-f,total)
    if k==0:
        return abs(total-1)
    S = list(combinations(range(d-1),k-1))
    I = {a:i for i,a in enumerate(S)}
    M = s.eye(len(S))
    for j,a in enumerate(S):
        b = tuple(i+1 for i in a)
        for i in range(d):
            if i in b:
                continue
            c = tuple(sorted(b+(i,)))
            step = d-1-c[-1]
            c = tuple(v+step for v in c)
            coeff = -s.Rational(m,i+1)*(-1)**sum(v>i for v in b)
            M[I[c[:-1]],j] -= coeff/s.Integer(t)**(step+1)
    a = M.det(method='domain-ge')
    assert a != 0
    assert all(q<=m for q in s.factorint(int(a.q)))
    return abs(int(a.p))

def power(h,a):
    p = h.get_modulus()
    r,b = s.Poly(1,x,modulus=p),s.Poly(x,x,modulus=p)%h
    while a:
        if a%2:
            r = (r*b)%h
        b = (b*b)%h
        a//=2
    return r

def rabin(h):
    p = h.get_modulus(); f = h.degree(); X = s.Poly(x,x,modulus=p)%h
    assert power(h,p**f)==X
    for q in factors(f):
        assert s.gcd(h,power(h,p**(f//q))-X).degree()==0

def harmonic(m,p):
    return s.Poly.from_list([m*pow(k,-1,p)%p for k in range(m,0,-1)],x,modulus=p)

def direct_check(m,f):
    d=m-1; total=(-1)**d*m
    k,t=(f,1) if f<=d-f else (d-f,total)
    if k==0:return
    C=s.zeros(d)
    for j in range(d-1):C[j+1,j]=1
    for i in range(d):C[i,d-1]=-s.Rational(m,i+1)
    S=list(combinations(range(d),k))
    W=s.Matrix([[C.extract(a,b).det() for b in S] for a in S])
    assert abs(int((s.eye(len(S))-W/t).det(method='domain-ge').p))==certificate(m,f)

expected = [(5,2017,3,4070307,3),(6,29,3,871,1),(7,43,5,3500201,1),(8,1666211,3,2776260762733,1),(9,29,3,871,1),(9,356749,5,16197659868255972161501,1)]
rows=[]; tests=0; certs=0
for m in range(2,10):
    for f in range(3,m,2):
        certs+=1
        if m<=7:direct_check(m,f)
        a=certificate(m,f)
        for p in factors(a):
            if p<=m:continue
            tests+=1
            P=harmonic(m,p); unit,fs=s.factor_list(P)
            assert s.Poly(unit,x,modulus=p)*prod(h**e for h,e in fs)==P
            for h,e in fs:
                h=h.monic();rabin(h)
                if h.degree()!=f or int(h.TC())%p!=p-1:continue
                d=(p**f-1)//(p-1)
                assert power(h,d).is_one
                for q in factors(d):
                    while d%q==0 and power(h,d//q).is_one:d//=q
                assert power(h,d).is_one and all(not power(h,d//q).is_one for q in factors(d))
                rows.append((m,p,f,d,gcd(d,p-1)))
assert sorted(rows)==expected
print('PASS',certs,'certificates',tests,'prime-factor checks',prove_prime.cache_info().currsize,'recursive prime proofs')
for row in rows:print(row)
