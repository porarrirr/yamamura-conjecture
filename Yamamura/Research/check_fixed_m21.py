"""Exact replay for n=21*q, q prime. Python 3.13 / SymPy 1.14.
Primality uses trial division, Lucas and elliptic-curve order certificates,
not probable-prime tests. Run from root: python3 Yamamura/Research/check_fixed_m21.py
"""
import math
import sympy as s

N=6460185754139826589425385991562497946311842995880863868165028580447794190018073
# Each entry is (a,b,x,y,certified prime divisor of the point order).
# Search used CM; the verifier needs only Hasse's bound and group law.
EC={
N:(0,15,5245518188155983133426729478462587145544427940664692855237862083707965418187469,322131167190790458261309613661385672226743943590271336554743841595621940904225,4886648245335128957093794947332358479190657110340420883291446141133),
4886648245335128957093794947332358479190657110340420883291446141133:(0,3,478705186426649713745545987608495340828013089704617167396729437890,168630100949122692141994946934192043138004266843116734066615928299,1628882748445042985697931649110784712277198730122416626054664926437),
1628882748445042985697931649110784712277198730122416626054664926437:(2,0,1493142519407956070223104011684885986254098835945548573883442849234,886015926075391983103968498819541569240971826886553749365328647692,814441374222521492848965824555391118409597702153157273564817913473),
814441374222521492848965824555391118409597702153157273564817913473:(17,0,43170016181368439614494686174263454798594350479855493254491421811,521358897111866039477163431650167840121720372973316677940273045519,185455599786906491735210032025977772345992370259089),
185455599786906491735210032025977772345992370259089:(11,0,72949912708074178720898591492844379928520437823323,25301103096484481781864405997519397675004933548734,27073810187869560837256941020606684923972125913),
25265412987851128466162867608649955695137:(0,4,17083649655808661292580160879461773929100,7274987308002759734118659213384548980362,155489990016869624811465471305895151),
4189947043349683567600619:(256527370001001034751043,342036493334668046334724,1361841669568667537535717,1888130346838634287668581,698324507224988444080697),
698324507224988444080697:(14,0,315855230989241969281231,150274510597872954622966,615328939820835293),
910249910977567:(0,11,344511437582687,731678463726543,303416644701481),
}
# (Lucas witness, factorization of n-1)
LC={
27073810187869560837256941020606684923972125913:(10,{2:3,3:3,11:2,41:1,25265412987851128466162867608649955695137:1}),
155489990016869624811465471305895151:(6,{2:1,3:1,5:2,7:1,19:1,1860163:1,4189947043349683567600619:1}),
615328939820835293:(2,{2:2,13:2,910249910977567:1}),
303416644701481:(7,{2:3,3:1,5:1,157:1,16104917447:1}),
16104917447:(5,{2:1,19:1,23:1,31:1,47:1,12647:1}),
18858053:(2,{2:2,59:1,79907:1}),
2911359469846237082261:(3,{2:2,5:1,7:1,29:1,43:1,19421:1,858676849757:1}),
858676849757:(2,{2:2,11:1,73:1,199:1,1343387:1}),
119788309997399:(7,{2:1,7:3,71:1,163:1,15088441:1}),
15088441:(29,{2:3,3:1,5:1,125737:1}),
2662245344180353:(10,{2:7,3:1,7:1,990418654829:1}),
990418654829:(2,{2:2,247604663707:1}),
247604663707:(2,{2:1,3:1,17:1,37:1,65608019:1}),
65608019:(2,{2:1,7:1,4686287:1}),
}

def add(P,Q,a,n):
    if P is None: return Q
    if Q is None: return P
    x,y=P; u,v=Q
    if x==u:
        if (y+v)%n==0: return None
        assert y==v
        k=(3*x*x+a)*pow(2*y,-1,n)%n
    else:
        k=(v-y)*pow(u-x,-1,n)%n
    z=(k*k-x-u)%n
    return z,(k*(x-z)-y)%n

def mul(k,P,a,n):
    R=None
    while k:
        if k&1: R=add(R,P,a,n)
        k//=2
        if k: P=add(P,P,a,n)
    return R

checked=set()
def prime(n):
    if n in checked: return
    assert n>=2
    if n in LC:
        a,fs=LC[n]
        assert math.prod(p**e for p,e in fs.items())==n-1
        for p,e in fs.items():
            assert p<n and e>0
            prime(p)
        assert pow(a,n-1,n)==1
        assert all(math.gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in fs)
    elif n in EC:
        a,b,x,y,q=EC[n]
        assert 2<q<n
        prime(q)
        assert q>(math.isqrt(math.isqrt(n))+2)**2
        assert math.gcd(n,6*(4*a**3+27*b*b))==1
        assert 0<=x<n and 0<=y<n and (y*y-x**3-a*x-b)%n==0
        # All inverses must exist modulo n, so every step reduces at each
        # prime divisor. Affine Q is nonidentity at every divisor.
        assert mul(q,(x,y),a,n) is None
    else:
        assert n<10**7
        assert all(n%d for d in range(2,math.isqrt(n)+1))
    checked.add(n)

def witness(n,p):
    assert n%p
    prime(p)
    b=n
    while b>=p: b//=p
    x=s.Symbol('x')
    H=s.Poly(sum(pow(k,-1,p)*x**k for k in range(1,b+1)),x,modulus=p).monic()
    one=s.Poly(1,x,modulus=p)
    z=s.Poly(x,x,modulus=p)%H
    R,T=one,one*0
    A,B=z,one
    a=n
    while a:
        if a&1:
            T=(T+R*B)%H
            R=(R*A)%H
        a//=2
        if a:
            B=(B+A*B)%H
            A=A*A%H
    r=int(H.resultant(T))%p*n%p
    return b,r,pow(r,(p-1)//2,p)

def main():
    x=s.Symbol('x')
    L=math.lcm(*range(1,22))
    H=sum(L//k*x**k for k in range(1,22))
    factors={3:[3]*4+[199,313,78163,73783],
             7:[113,1009,1303,1018907,2911359469846237082261,119788309997399],
             21:[547,2017,2662245344180353,N]}
    y=[3,3,5,18858053]
    assert H.subs(x,1)==math.prod(y)
    for d,fs in factors.items():
        assert s.resultant(s.cyclotomic_poly(d,x),H,x)==math.prod(fs)
    allf=set(y).union(*map(set,factors.values()))
    for q in allf: prime(q)
    exceptions={q for q in allf if q%4==1}
    exceptions.update(q for q in range(2,22) if q%4==1 and q not in {9,21})
    cases=[(5,23,4,7),(13,5,2,3),(17,5,2,2),
           (18858053,5,1,3),(313,5,2,3),(113,5,3,3),
           (1009,17,4,14),(2911359469846237082261,17,4,6),
           (2017,5,2,2),(2662245344180353,13,1,7),(N,5,2,3)]
    assert {q for q,p,b,r in cases}==exceptions
    for q,p,b,r in cases:
        prime(q)
        assert witness(21*q,p)==(b,r,p-1)
    print('certified primes:',len(checked),'complete exception set:',len(exceptions))
    print('all exact norm factorizations and 11 local witnesses verified')

if __name__=='__main__': main()
