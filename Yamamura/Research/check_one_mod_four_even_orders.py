"""Exact replay for odd-exponent even-order cofactor families. Python stdlib only."""
from math import comb, gcd, isqrt, prod
from functools import lru_cache
from fractions import Fraction

COUNTS={53:[3,4,4,4,2],61:[3,6,4],73:[1,2],89:[1,2,4],97:[3,6,6,14,6,6,10,8,12,3],101:[1,2,8,7,4,6,6,6,4],113:[1,2],137:[3,6,6,4,10,4,5],149:[1,2],157:[1,2],173:[3,6,6,7,10,10,14,14,15,16,14,10,10,12,6,10,12,16,16,14,14,8,4,4,8,7,10,4,2,2,2,2],181:[1,2,8,4,4],193:[1,2],197:[1,2,4,4,4,4,6,6,6,4]}
EXCEPTIONS={101:(1061426547869,19),173:(46300288141535618029504838014554721549,67)}
FACTORS={53:{941:1,795398356293665458247:1},61:{165120491:1,5604227960876353481:1},101:{173:1,8461959995611236799242512570583409065671:1}}
CERT={4419869:(2,{2:2,179:1,6173:1}),7906072761998941:(6,{2:2,3:1,5:1,239:1,124739:1,4419869:1}),795398356293665458247:(5,{2:1,11:1,17:1,269:1,7906072761998941:1}),165120491:(2,{2:1,5:1,17:1,29:1,33493:1}),116468393:(3,{2:3,269:1,54121:1}),20265500383:(3,{2:1,3:1,29:1,116468393:1}),3972038075069:(2,{2:2,7:2,20265500383:1}),5604227960876353481:(3,{2:3,5:1,7:1,5039:1,3972038075069:1}),10247893:(5,{2:2,3:1,277:1,3083:1}),331728845941:(2,{2:2,3:2,5:1,139:1,173:2,443:1}),3678589:(6,{2:2,3:3,34061:1}),2221867757:(2,{2:2,151:1,3678589:1}),17689383044715077384089:(13,{2:3,3:1,331728845941:1,2221867757:1}),8461959995611236799242512570583409065671:(13,{2:1,5:1,661:1,2543:1,2777:1,10247893:1,17689383044715077384089:1})}

@lru_cache(None)
def prime(q):
    assert q>=2
    if q<1000000:
        assert all(q%d for d in range(2,isqrt(q)+1))
    else:
        a,f= CERT[q]
        M=prod(r**e for r,e in f.items())
        assert (q-1)%M==0 and M*M>q
        for r in f:
            assert r<q; prime(r)
            assert gcd(pow(a,(q-1)//r,q)-1,q)==1
        assert pow(a,q-1,q)==1
    return True

def even_order(a,p):
    assert a%p
    u=p-1
    while u%2==0:u//=2
    return pow(a,u,p)!=1

@lru_cache(None)
def powers(B,K):
    S=[]
    for j in range(K):
        num=B**(j+1)-sum(comb(j+1,i)*S[i] for i in range(j))
        assert num%(j+1)==0
        S.append(num//(j+1))
    return tuple(S)

@lru_cache(None)
def coeffs(p,K):
    M=p**K
    return tuple(sum(pow(s,-j-1,M) for s in range(1,p))%M for j in range(K))

@lru_cache(None)
def units(N,p,K):
    B,r=divmod(N,p); M=p**K
    return (sum((-p)**j*S*c for j,(S,c) in enumerate(zip(powers(B,K),coeffs(p,K))))+sum(pow(B*p+s,-1,M) for s in range(1,r+1)))%M

def hres(n,p,K):
    h=0;t=n
    while t>=p:h+=1;t//=p
    return sum(p**(h-j)*units(n//p**j,p,h+K) for j in range(h+1))%p**(h+K),h

def tree(p):
    cur=[0];ns=[];counts=[]
    # The final extra iteration must be empty, not just cut off.
    for _ in range(len(COUNTS[p])+1):
        nxt=[]
        for a in cur:
            res,h=hres(a,p,2)
            assert res%p**(h+1)==0
            val=res//p**(h+1)
            for r in range(p):
                n=p*a+r
                if n and (val+units(r,p,1))%p==0:nxt.append(n)
        if not nxt:
            assert counts==COUNTS[p];return ns
        counts.append(len(nxt));ns+=nxt;cur=nxt
    raise AssertionError('tree did not terminate')

def main():
    total=controls=0
    for p in COUNTS:
        prime(p);assert p%4==1
        ns=tree(p);total+=len(ns);ex=[]
        for n in ns:
            if n%4==1 and n%p:
                R,h=hres(n,p,2); assert R%p**(h+1)==0
                v=R//p**h
                assert v!=0 # no deep harmonic exceptions
                if v==p*(p-1):ex.append(n)
        if p in EXCEPTIONS:
            n,r=EXCEPTIONS[p];assert ex==[n] and n%r==0 and n>r
            prime(r);assert not even_order(p,r)
        else:assert not ex
        # Direct independent comparisons for modest N, including complete blocks.
        for N in range(0,3*p+1, max(1,p//9)):
            for K in (1,2,3):
                M=p**K
                assert units(N,p,K)==sum(pow(k,-1,M) for k in range(1,N+1) if k%p)%M
                controls+=1
            H=sum((Fraction(1,k) for k in range(1,N+1)),Fraction())
            R,h=hres(N,p,2); H*=p**h; M=p**(h+2)
            assert R==H.numerator*pow(H.denominator,-1,M)%M
            controls+=1
        print(p,len(ns),'closed',ex,flush=True)
    rev=[]
    for p,fs in FACTORS.items():
        H=sum((Fraction(1,k) for k in range(1,p+1)),Fraction())
        assert H.numerator==prod(q**e for q,e in fs.items())
        for q in fs:
            prime(q)
            if q%4==1 and q!=p:
                assert (H.numerator+q*H.denominator)%q**2!=0
                assert H.numerator%q**2!=0
                rev.append((p,q,(H.numerator+q*H.denominator)%q**2))
    print('PASS',total,'nodes;',controls,'direct comparisons;',prime.cache_info().currsize,'certified primes; reverse',rev)

if __name__=='__main__':main()
