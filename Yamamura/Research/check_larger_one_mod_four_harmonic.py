"""Exact harmonic tree certificates; Python 3.13.5, SymPy 1.14.0 (bands).
Do not use Python -O. No finite bound on m is inferred from a capped tree.
"""
from functools import lru_cache
from math import comb, isqrt

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

def odd_order(p,r):
    t=r-1
    while t%2==0:
        t//=2
    return pow(p,t,r)==1

def analyze(p,max_depth=70,max_nodes=3000):
    @lru_cache(None)
    def invprefix(K):
        mod=p**K
        inv=[pow(s,-1,mod) for s in range(1,p)]
        rows=[]
        powers=inv[:]
        for j in range(K):
            row=[0]
            for v in powers:
                row.append((row[-1]+v)%mod)
            rows.append(row)
            powers=[a*b%mod for a,b in zip(powers,inv)]
        return rows

    def unit_sum(n,K):
        mod=p**K
        B,r=divmod(n,p)
        rows=invprefix(K)
        S=[B]
        for j in range(1,K):
            num=B**(j+1)-sum(comb(j+1,i)*S[i] for i in range(j))
            assert num%(j+1)==0
            S.append(num//(j+1))
        return sum((-p)**j*(S[j]*rows[j][-1]+B**j*rows[j][r]) for j in range(K))%mod

    def hmod(n,K):
        h=0; a=n
        while a>=p:
            a//=p; h+=1
        mod=p**(h+K)
        total=0; a=n
        for j in range(h+1):
            total=(total+p**(h-j)*unit_sum(a,K+j))%mod
            a//=p
        assert total%p**h==0,(p,n,K)
        return total//p**h

    for n in (0,1,p-1,p,p+3,2*p+5):
        for K in (1,2,3):
            mod=p**K
            assert unit_sum(n,K)==sum(pow(k,-1,mod) for k in range(1,n+1) if k%p)%mod
    buckets={}
    for r,v in enumerate(invprefix(1)[0]):
        buckets.setdefault(v,[]).append(r)
    current=[0]; total=0; exceptions=[]
    for depth in range(1,max_depth+1):
        nxt=[]
        for a in current:
            h=hmod(a,2)
            assert h%p==0
            for r in buckets.get((-h//p)%p,[]):
                n=p*a+r
                if n:
                    nxt.append(n)
        if not nxt:
            return True,total,depth-1,exceptions
        total+=len(nxt)
        for n in nxt:
            if n%4==1 and n%p:
                h=hmod(n,2)
                if h in (0,p*p-p):
                    exceptions.append((n,h))
        if total>max_nodes:
            break
        current=nxt
    return False,total,depth,exceptions

EXPECTED={
229:(65,16),233:(176,20),269:(106,19),313:(79,10),
401:(13,4),409:(9,3),421:(23,4),433:(205,29),
449:(3,2),457:(323,35),461:(3,2),509:(13,3),521:(1763,60),
541:(3,2),557:(3,2),569:(3,2),577:(265,27),593:(3,2),
601:(13,3),613:(103,20),617:(111,18),641:(17,3),653:(3,2),
673:(746,50),677:(141,20),701:(23,5),709:(3,2),733:(71,11),
757:(3,2),761:(35,5),769:(3,2),773:(23,4),797:(25,8),
809:(27,6),821:(154,15),829:(215,22),853:(3,2),857:(1261,58),
877:(39,12),881:(3,2),929:(7,2),937:(41,8),941:(109,24),
953:(11,3),977:(3,2),997:(7,3)}
# Every exceptional node except the p=433 node has a certified odd-order divisor.
EXCEPTIONS={
233:[(8649296257491854461,0,7)],
433:[(17791676830924374721630771744271352293524027372510757550456420852609526321,0,None)],
521:[(141149365,270920,5),
(22626477102242959328033754253889785718131937012254642025222928114118203785,0,5),
(2456660068039711661120754780404575486141316694207826829860115268347977242994273997203849793792082582903312492301,270920,2837)],
613:[(7479914973678283346283027673,375156,47)],
673:[(110750684641450696167522166457847377291475292685876509744922058929,452256,598141)]}
BANDS={
229:[1,2,3,5,6,7,8,11,12,13,16,17,18,20,22,23,24,25,26,28,30,32,34,35,37,39,40,41,48,53,56,59],
233:[1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,21,22,23,24,25,27,28,29,31,32,33,34,36,37,40,43,44,45,46,47,48,49,51,53,56,59,60,62,63,64],
269:[1,2,3,6,7,8,9,10,13,14,15,18,19,24,25,29,30,32,34,36,37,42,43,44,45,46,47,49,52,54,55,56,58,60,61,64],
313:[1,2,3,4,5,7,8,9,10,12,13,14,15,16,17,19,20,23,25,27,28,29,30,31,35,38,39,40,41,46,47,48,50,54,56,57,60,61,62,64]}

def check_bands(p):
    from sympy import Poly,symbols
    x=symbols('x')
    good=[]
    for b in range(1,65):
        f=Poly.from_list([pow(k,-1,p) for k in range(b,0,-1)],x,modulus=p)
        c,factors=f.factor_list()
        product=Poly(c,x,modulus=p)
        safe=True
        for g,e in factors:
            assert g.is_irreducible and g.LC()==1
            product*=g**e
            if g.degree()%2==0 or g==Poly(x-1,x,modulus=p):
                continue
            u=p-1
            while u%2==0:
                u//=2
            if pow(-int(g.TC())%p,u,p)==1:
                safe=False
        assert product==f
        if safe:
            good.append(b)
    assert good==BANDS[p],(p,good)
    return len(good)

def main():
    assert len(EXPECTED)==46
    assert set(EXPECTED)=={229,233,269,313}|{p for p in range(401,1000,4) if prime(p) and p!=661}
    for p,(count,depth) in EXPECTED.items():
        assert prime(p) and p%4==1
        closed,c,d,exc=analyze(p)
        expected=EXCEPTIONS.get(p,[])
        assert (closed,c,d)==(True,count,depth),(p,closed,c,d)
        assert sorted(exc)==sorted((m,h) for m,h,r in expected),(p,exc)
        for m,h,r in expected:
            if r is not None:
                assert prime(r) and m%r==0 and odd_order(p,r)
            else:
                assert p==433 and h==0
                assert prime(15401) and prime(46414793)
                assert m%15401==m%46414793==0
        print(p,count,depth,exc,flush=True)
    closed,c,d,exc=analyze(661)
    assert not closed and (c,d)==(3039,45)
    print("661 capped, not proved",c,d,exc)
    print("safe bands",sum(check_bands(p) for p in BANDS))
    print("complete trees",len(EXPECTED),"nodes",sum(c for c,d in EXPECTED.values()))

if __name__=='__main__':
    main()
