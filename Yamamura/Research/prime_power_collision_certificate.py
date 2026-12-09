"""Independent exact certificate, standard Python only."""
from math import isqrt
from functools import reduce
from operator import mul

n, q, p, w = 7**6, 7, 1411789, 531441
assert p == 12*n+1
assert all(p % j for j in range(2,isqrt(p)+1))
assert pow(w,n,p)==1 and pow(w,n//q,p)!=1

def transform(a, root):
    # Decimation in frequency: split output indices, not input residues.
    N = len(a)
    if N == 1:
        return a
    d = N//q
    assert N == q*d
    out = [0]*N
    root_d = pow(root,d,p)
    root_q = pow(root,q,p)
    for r in range(q):
        weights = [pow(root_d,r*h,p) for h in range(q)]
        step = pow(root,r,p)
        x = 1
        b = []
        for j in range(d):
            b.append(x*sum(weights[h]*a[j+h*d] for h in range(q))%p)
            x = x*step%p
        out[r::q] = transform(b,root_q)
    return out

a = [0]*n
a[0] = (1+pow(n,-1,p))%p
for j in range(1,n):
    a[j] = pow(j,-1,p)
v = transform(a,w)
zeros = [k for k in range(1,n) if v[k]==0]
assert zeros == [95197,96537],zeros
assert [k%q for k in zeros] == [4,0]
# Direct rational Horner mod p², independently of the transform and Newton lifting.
pp=p*p
inv=[pow(j,-1,pp) for j in range(1,n+1)]
def horner(z):
    s=0
    for c in reversed(inv):
        s=(s*z+c)%pp
    return (s*z+1)%pp
units=[]
for k in zeros:
    z=pow(w,k,p)
    t=horner(z)
    assert t%p==0 and t!=0
    units.append(t//p)
    print('root index',k,'root',z,'valuation',1,'normalized unit',t//p)
assert units == [474083,777654]
# Independent direct mod p checks across each of the 7 cyclotomic residue classes.
for k in [0,1,2,3,4,5,6,7,17,101,1001,17000,95197,96537,n-1]:
    assert horner(pow(w,k,p))%p==v[k]
unit=1
for k in range(1,n):
    if v[k]:
        unit=unit*v[k]%p
for u in units:
    unit=unit*u%p
# disc(F_n)=n*prod(F_n(z)) since n=1 mod 4.
unit=unit*n%p
legendre=pow(unit,(p-1)//2,p)
print('normalized discriminant unit mod p:',unit,'Euler criterion:',legendre)
assert legendre in (1,p-1)
print('all',n-1,'nonidentity roots checked; two valuation-one factors, total valuation two')
