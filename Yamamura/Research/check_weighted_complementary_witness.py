from math import gcd, lcm, prod
from itertools import combinations
from random import Random
import sympy as S

XVAR = S.symbols('x')
def actual_norms(n):
    L = lcm(*range(1,n+1))
    full = S.Poly(L+sum((L//k)*XVAR**k for k in range(1,n+1)), XVAR)
    R = {}
    for d in S.divisors(n):
        if d == 1: continue
        c = [0]*d; c[0] = L
        for k in range(1,n+1): c[k%d] += L//k
        phi = S.Poly(S.cyclotomic_poly(d,XVAR),XVAR)
        A = S.Poly.from_list(c[::-1],XVAR)
        r = abs(int(S.resultant(A,phi)))
        assert r == abs(int(S.resultant(full,phi)))
        R[int(d)] = r
    return R

def stripped(a,b):
    for p in S.primerange(2,b+1):
        while a%p==0: a//=p
    return a

def sig(a, ps):
    return tuple(pow(a%p,(p-1)//2,p) for p in ps)

def minimum(a,b,cap):
    ps=list(S.primerange(3,b+1)); M=prod(S.primerange(2,b+1)); target=sig(a,ps)
    return next(i for i in range(1,cap+1,2) if gcd(i,M)==1 and sig(i,ps)==target)

def parity(x): return bin(x).count("1")%2

def test_profiles():
    rng=Random(19373); primes=[3,5,7,11,13,17,19]
    for _ in range(1000):
        d=5; full=(1<<d)-1; basis=[1,2,4]; cuts=list(range(1,8)); weights={x:rng.randrange(5) for x in cuts}
        if not sum(weights.values()): weights[1]=1
        rows={p:[rng.randrange(4) for _ in range(d)] for p in primes}
        R=[prod(p**a[i] for p,a in rows.items()) for i in range(d)]
        def K(x):return prod(p for p,a in rows.items() if sum(a[i] for i in range(d) if (x>>i)&1)%2)
        def C(x):return gcd(prod(R[i] for i in range(d) if (x>>i)&1),prod(R[i] for i in range(d) if not (x>>i)&1))
        Q={l:gcd(*(C(x) for x in cuts if parity(l&x))) for l in cuts}
        B={l:sum(weights[x] for x in cuts if parity(l&x)) for l in cuts}
        P={l:prod(p for p,a in rows.items() if sum(a)%2==0 and sum((a[i]%2)<<i for i in range(3))==l) for l in cuts}
        assert all(Q[l]%P[l]==0 for l in cuts)
        assert all(gcd(P[l],P[m])==1 for l,m in combinations(cuts,2))
        budget=lcm(*(Q[l]**B[l] for l in cuts))
        actual=prod(P[l]**B[l] for l in cuts)
        assert budget%actual==0
        lhs=prod((K(x)*K(x^full))**weights[x] for x in cuts)
        assert lhs==K(full)**sum(weights.values())*actual**2
        assert lhs<=K(full)**sum(weights.values())*budget**2
    print('1000 weighted global profiles passed')

def test_actual():
    R=actual_norms(49)
    for b,expected in [(17,(919,919)),(49,(67999,170101))]:
        a,c=(stripped(R[d],b) for d in (7,49))
        assert gcd(a,c)==1
        assert (minimum(a,b,200000),minimum(c,b,200000))==expected
        if b==17: # all small local square tests, including 2
            assert a==R[7] and c==R[49] and a*c%8==1
            assert all(v==1 for v in sig(a*c,list(S.primerange(3,b+1))))
        print('n=49 cutoff',b,'kernel product lower bound',prod(expected))
    R={d:stripped(a,17) for d,a in actual_norms(99).items()}
    assert [(d,e,gcd(R[d],R[e])) for d,e in combinations(R,2) if gcd(R[d],R[e])>1]==[(3,9,19)]
    def C(ds):return gcd(prod(R[d] for d in ds),prod(R[d] for d in R if d not in ds))
    cuts={1:{11},2:{3},3:{11,3}}
    c={x:C(ds) for x,ds in cuts.items()}
    q={l:gcd(*(c[x] for x in cuts if parity(l&x))) for l in cuts}
    assert c=={1:1,2:19,3:19} and q=={1:1,2:19,3:1}
    w={1:2,2:1,3:0}; b={l:sum(w[x] for x in cuts if parity(l&x)) for l in cuts}
    assert lcm(*(q[l]**b[l] for l in cuts))==19
    assert lcm(*c.values())**max(b.values())==19**3
    assert R[3]%19==R[9]%19==0 and R[3]%361 and R[9]%361
    print('n=99 actual weighted collision budget 19 versus',19**3)

if __name__=='__main__':
    test_profiles(); test_actual()
