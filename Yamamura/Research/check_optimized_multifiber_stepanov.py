import math
from collections import Counter, defaultdict
from itertools import product
import numpy as np
import sympy as sp


def params(n, k=1):
    t = int(sp.integer_nthroot(2*k*n, 3)[0])
    a, b, c = t*t//(2*k), 2*t, t
    d = 2*a
    assert a >= 1 and a*c <= n and d <= n
    assert a*b*c > k*(d*a+d*(d-1)//2)
    return a,b,c,d,(a-1+n*(b+c-2))//d


def old_bound(n):
    t = int(sp.integer_nthroot(n, 3)[0])
    return (t*t-1+n*(3*t-2))//(t*t)


def echelon(a, p):
    a = np.array(a, dtype=np.int64, copy=True) % p
    i = 0
    pivots = []
    for j in range(a.shape[1]):
        if i == a.shape[0]:
            break
        nz = np.flatnonzero(a[i:,j])
        if len(nz) == 0:
            continue
        k = i+int(nz[0])
        a[[i,k]] = a[[k,i]]
        a[i,j:] = a[i,j:]*pow(int(a[i,j]),-1,p)%p
        a[i+1:,j:] = (a[i+1:,j:] - a[i+1:,j:j+1]*a[i,j:])%p
        pivots.append(j)
        i += 1
    return a,pivots


def kernel(a,p):
    r,pivots=echelon(a,p)
    v=np.zeros(a.shape[1],dtype=np.int64)
    free=next(j for j in range(len(v)) if j not in pivots)
    v[free]=1
    for i,j in reversed(list(enumerate(pivots))):
        v[j]=-int(r[i,j+1:] @ v[j+1:])%p
    assert np.all(a @ v%p==0)
    return v


def step(poly,n,p):
    out=defaultdict(int)
    for (a,b,c),v in poly.items():
        out[a,b,c]+=(a+n*b)*v
        out[a+1,b,c]-=(a+n*b)*v
        if c:
            out[a+1,b,c-1]+=c*v
            out[a+1,b+1,c-1]-=c*v
    return {k:v%p for k,v in out.items() if v%p}


def check(n,p,constant=1,points=(),zero_fiber=True):
    assert sp.isprime(p) and p>n
    x=sp.Symbol('x')
    F=sp.Poly.from_dict({(0,):constant,**{(i,):pow(i,-1,p) for i in range(1,n+1)}},x,modulus=p)
    X=sp.Poly(x,x,modulus=p)
    pairs=([(0,1)] if zero_fiber else [])+[(int(F.eval(z))%p,pow(z,n,p)) for z in points]
    pairs=list(dict.fromkeys(pairs))
    assert len(pairs)==len(points)+int(zero_fiber) and all(v for u,v in pairs)
    a,b,c,d,bound=params(n,len(pairs))
    # Jet independence in the Hermite basis exp(-i*T)*T^j.
    jets=[[math.prod(range(k-j+1,k+1))*pow(-i,k-j,p)%p if k>=j else 0
           for i,j in product(range(a),range(c))] for k in range(a*c)]
    assert len(echelon(jets,p)[1])==a*c
    monomials=list(product(range(a),range(b),range(c)))
    rows=d*a+d*(d-1)//2
    mat=np.zeros((len(pairs)*rows,len(monomials)),dtype=np.int64)
    for col,mon in enumerate(monomials):
        f={mon:1}; offset=0
        for j in range(d):
            for (i,l,k),v in f.items():
                assert i<a+j
                for h,(u,w) in enumerate(pairs):
                    term=v*pow(w,l,p)*pow(u,k,p)
                    mat[h*rows+offset+i,col]=(mat[h*rows+offset+i,col]+term)%p
            offset+=a+j
            f=step(f,n,p)
    v=kernel(mat,p)
    fp=[F**i for i in range(c)]
    psi=sp.Poly(0,x,modulus=p)
    for (i,j,k),coeff in zip(monomials,v):
        if coeff:
            psi+=int(coeff)*fp[k]*X**(i+n*j)
    assert not psi.is_zero and psi.degree()<=a-1+n*(b+c-2)
    g=sp.Poly(1,x,modulus=p)
    for u,w in pairs:
        h=X**n-w
        if w==1:
            h=h.exquo(X-1)
        g*=sp.gcd(F-u,h)
    assert psi.rem(g**d).is_zero and g.degree()<=bound
    print('control',n,p,constant,'fibers',len(pairs),'gcd degree',g.degree(),'aux degree',psi.degree(),'bound',bound)


for n,p in [(8,11),(9,11),(25,751),(27,31),(49,61)]:
    check(n,p)
check(27,31,constant=0)
check(25,751,points=(2,3))
check(49,197,points=(2,3,4),zero_fiber=False)

q,r,p=1583,1627,614336815951051
n=(q*r)**2
assert all(sp.isprime(z) for z in (q,r,p)) and p>n
k=n.bit_length()-1
assert 3*2**k<=2*n and 4*n<7*2**k
f=int(sp.n_order(p,n)); B=int(sp.n_order(p,q*r)); J=n//math.gcd(n,pow(p,B,n)-1)
a,b,c,d,bound=params(n)
assert (n,f,B,J,old_bound(n),bound)==(6633411442681,1018000389,643083,1583,1059105234,840606342)
assert f%2==1 and J*(J+1)*B<=n and bound<f<=old_bound(n)
eligible=[L for L in sp.divisors(n) if L<n and f==L*int(sp.n_order(p,n//L))]
assert eligible==[1,1583] and all((L+1)*f<=n for L in eligible)
print('strict #266 separation',n,p,'order',f,'old bound',old_bound(n),'new bound',bound,'eligible fibers',eligible)

# Direct split-fiber populations: check simultaneous bounds for every prefix k<=sqrt(n).
for n,p in [(25,751),(49,197),(125,251),(441,883),(841,10093)]:
    assert sp.isprime(p) and p>n and (p-1)%n==0
    h=pow(int(sp.primitive_root(p)),(p-1)//n,p)
    assert int(sp.n_order(h,p))==n
    counts=Counter()
    inv=[0]+[pow(i,-1,p) for i in range(1,n+1)]
    for j in range(1,n):
        z=pow(h,j,p); value=0
        for i in range(n,0,-1):
            value=(value+inv[i])*z%p
        counts[(1+value)%p]+=1
    sizes=sorted(counts.values(),reverse=True)
    for k in range(1,math.isqrt(n)+1):
        assert sum(sizes[:k])<=params(n,k)[-1]
    print('split population',n,p,'distinct values',len(sizes),'collision pairs',sum(a*(a-1)//2 for a in sizes))
