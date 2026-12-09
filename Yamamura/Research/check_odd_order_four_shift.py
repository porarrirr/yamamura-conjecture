from math import isqrt
from sympy import cyclotomic_poly, factorint, jacobi_symbol, primerange, n_order

def negative(r):
    f=factorint(r)
    sf=all(a==1 for a in f.values())
    bad=len(f)==1 and next(iter(f))%8 in (3,5)
    return sf != bad

def selected(s):
    m=next(t for t in (s-2,s+2) if t>1 and t%8 in (1,7))
    f=factorint(m)
    good=[q for q in f if q%8 in (1,7)]
    if good: return int(min(good))
    repeated=[q for q,a in f.items() if a>=2]
    if repeated: return int(min(repeated)**2)
    q,r=sorted(f)[:2]
    return int(q*r)

checks=0
for r in range(3,502,2):
    B=int(cyclotomic_poly(r,2))
    assert jacobi_symbol(51,B)==(-1 if negative(r) else 1),(r,B)
    checks+=1
for s in range(5,20002,2):
    r=selected(s)
    assert (s*s-4)%r==0 and negative(r)
    f=factorint(r)
    assert len(f)==1 or all(q%8 in (3,5) for q in f)

# Every actual prime here is primitive, from one of the negative-index pools.
# Scan s<=20001 and p<=200000, all powers in band.
roots=set(); hard=set(); witnesses=0; ramified=0; examples={}; selected_hits=set()
for p in primerange(5,200001):
    if pow(51,(p-1)//2,p)!=p-1 or p%8 not in (1,7):continue
    r=int(n_order(2,p))
    if r<=1 or r%2==0 or not negative(r):continue
    pe=p;e=1
    while 2*pe<=20001**2:
        lo=isqrt(2*pe-1)+1;hi=min(20001,isqrt(3*pe-1))
        for sign in (-2,2):
            for s in range(lo+(sign-lo)%r,hi+1,r):
                if s<5 or s%2==0:continue
                n=s*s; C=(pow(2,n,p)+1)*pow(3,-1,p)%p
                assert pow(C,(p-1)//2,p)==p-1
                roots.add(s);witnesses+=1;ramified+=s%p==0
                if r==selected(s):selected_hits.add(s)
                M=1<<(n.bit_length()-1)
                if 6*M<=4*n<7*M:
                    hard.add(s);kind='prime' if len(factorint(r))==1 and list(factorint(r).values())==[1] else ('prime-power' if len(factorint(r))==1 else 'mixed')
                    examples.setdefault(kind,(s,n,p,e,r,C))
        e+=1;pe*=p
print('jacobi',checks,'selected',len(range(5,20002,2)),'triples',witnesses,'roots',len(roots),'hard',len(hard),'ramified',ramified,'selected_hits',len(selected_hits),'examples',examples)
# n=25: s±2=3,7, the only negative index is 7; Phi_7(2)=127.
assert selected(5)==7 and int(cyclotomic_poly(7,2))==127
