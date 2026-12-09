from itertools import product
from math import lcm
from sympy import Poly, Symbol, cyclotomic_poly, divisors

def span(gs):
    s={0}
    for g in gs:s |= {a^g for a in s}
    return s

def dot(x,y):return bin(x&y).count("1")%2
def col(a,b,v,k):return (v<<(k*a))^(v<<(k*b))

k=2; edges=[(0,1,1),(1,2,2),(0,2,3)]
gs=[col(a,b,v,k) for a,b,v in edges]
y=2^(2<<k)
assert y not in span(gs)
for c in range(1,4):
    projected=sum(dot(c,(y>>(k*d))&3)<<d for d in range(3))
    assert projected in span([(1<<a)^(1<<b) for a,b,v in edges if dot(c,v)])
certs=[z for z in range(64) if all(not dot(z,g) for g in gs) and dot(z,y)]
assert 7 in certs
for labs in product(range(4), repeat=3):
    g=[col(a,b,v,2) for (a,b),v in zip([(0,1),(1,2),(0,2)],labs)]
    s=span(g); dual=[z for z in range(64) if all(not dot(z,x) for x in g)]
    assert s=={v for v in range(64) if all(not dot(v,z) for z in dual)}
print('64 labelled graphs, 4096 vector decisions, strict example witness',certs[0])
x=Symbol('x')
for n in (9,81,441):
    L=lcm(*range(1,n+1)); ds=divisors(n)[1:]
    rows=[]
    for p in (3,5,7,11,13,17,19,23,29,31):
        A=Poly.from_list([L//i%p for i in range(n,0,-1)]+[L%p],x,modulus=p)
        vals=[]
        for d in ds:
            phi=Poly(cyclotomic_poly(d,x),x,modulus=p)
            vals.append(int(phi.resultant(A.rem(phi)))%p)
        if all(vals):
            signs=[int(pow(v,(p-1)//2,p)==p-1) for v in vals]
            rows.append((p, signs, sum(signs)%2))
    if n==441:
        assert (13,[0,0,1,1,0,0,1,0],1) in rows
    print(n,ds,rows)
