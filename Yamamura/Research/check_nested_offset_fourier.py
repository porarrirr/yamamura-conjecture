from fractions import Fraction
from itertools import product
from math import prod, isqrt
from sympy import isprime, n_order, jacobi_symbol

layers = {1: {11:1}, 2:{251:1,4051:1}}
qs = sorted(q for fs in layers.values() for q in fs)
checks=0
for a, fs in layers.items():
    r=5**a; x=2**(r//5); L=x**4-x**3+x*x-x+1
    assert prod(q**v for q,v in fs.items())==L and L%3==2
    assert all(isprime(q) and n_order(2,q)==2*r for q in fs)
    assert any(v%2 for v in fs.values())
    checks+=1

def lc(x,q):
    x%=q
    return 0 if not x else (1 if pow(x,(q-1)//2,q)==1 else -1)

def eps(a): return 1 if a%2 else -1

def character(a,x,q):
    return lc(x*x+2-5**a,q) if any(q in layers[b] and layers[b][q]%2 for b in range(1,a+1)) else 1

safe={q:[x for x in range(q) if lc(x*x+2,q)==-1] for q in qs}
for q,xs in safe.items():
    assert 2*len(xs)==q-lc(-2,q)
    for x in xs:
        for a in range(1,101):
            assert (x*x+2-pow(5,a,q))%q!=0
            checks+=1

for a,fs in layers.items():
    for q in fs:
        xs=safe[q]; s=sum(lc(x*x+2-5**a,q) for x in xs)
        fg=sum(lc((x*x+2)*(x*x+2-5**a),q) for x in range(q))
        zeros=sum(lc(x*x+2-5**a,q) for x in range(q) if (x*x+2)%q==0)
        assert 2*s==-1-fg-zeros
        assert fg*fg<=9*q
        assert (abs(s)*(q-1)) <= len(xs)*(3*isqrt(q)+6)
        checks+=1

for aa in [(1,), (2,), (1,2)]:
    relevant=[q for q in qs if any(q in layers[b] for b in range(1,max(aa)+1))]
    dist={(1,)*len(aa):1}
    for q in relevant:
        hist={}
        for x in safe[q]:
            z=tuple(character(a,x,q) for a in aa)
            assert 0 not in z
            hist[z]=hist.get(z,0)+1
        nd={}
        for u,c in dist.items():
            for v,d in hist.items():
                w=tuple(x*y for x,y in zip(u,v)); nd[w]=nd.get(w,0)+c*d
        dist=nd
    total=prod(len(safe[q]) for q in relevant)
    dist={tuple(eps(a)*x for a,x in zip(aa,w)):c for w,c in dist.items()}
    assert sum(dist.values())==total
    moments={}
    for bits in product((0,1),repeat=len(aa)):
        moment=Fraction(prod(eps(a) for a,b in zip(aa,bits) if b))
        for q in relevant:
            moment*=Fraction(sum(prod(character(a,x,q) for a,b in zip(aa,bits) if b) for x in safe[q]),len(safe[q]))
        moments[bits]=moment
        assert moment==Fraction(sum(c*prod(z for z,b in zip(w,bits) if b) for w,c in dist.items()),total)
    for signs in product((-1,1),repeat=len(aa)):
        v=sum(moment*prod(z for z,b in zip(signs,bits) if b) for bits,moment in moments.items())/2**len(aa)
        assert v==Fraction(dist.get(signs,0),total)
        assert v>0
    print('exponents',aa,'safe classes',total,'joint counts',dist)

prime_controls=0
for a in (1,2):
    r=5**a; C=(2**r+1)//3
    for s in range(3,3000,2):
        n=s*s; p=(n-r+2)//2
        if p<=3 or 3*p<=n or not isprime(p) or C%p==0: continue
        sign=eps(a)*int(jacobi_symbol(n-r+2,C))
        assert sign==lc(3*(pow(2,n,p)+1),p)
        prime_controls+=1
assert 1250>35**2 and 5*9**2>20**2 and Fraction(30,34)==Fraction(15,17)<1
print('exact checks',checks,'prime controls',prime_controls)
