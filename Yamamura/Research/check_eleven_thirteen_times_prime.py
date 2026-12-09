from math import gcd, isqrt, lcm, prod
from functools import cache

# Lucas witnesses and full factorizations of n-1; small leaves use trial division.
CERT = {
 1888723: (2, {2:1,3:2,11:1,9539:1}),
 152204631679: (6,{2:1,3:2,11:2,37:1,1888723:1}),
 168427577: (3,{2:3,2423:1,8689:1}),
 1020223: (3,{2:1,3:3,7:1,2699:1}),
 102022301: (2,{2:2,5:2,1020223:1}),
 749036307444289: (11,{2:6,3:1,38239:1,102022301:1}),
 442897882861745106867905569451: (6,{2:1,5:2,11:1,13:1,491:1,168427577:1,749036307444289:1}),
 177463067: (2,{2:1,11:1,157:1,191:1,269:1}),
 343924541: (2,{2:2,5:1,31:1,113:1,4909:1}),
 687849083: (2,{2:1,343924541:1}),
 120602994207489750269: (2,{2:2,13:1,19:1,177463067:1,687849083:1}),
 368005755024041: (3,{2:3,5:1,7:1,107:1,179:1,521:1,131711:1}),
 171615817: (10,{2:3,3:2,17:1,149:1,941:1}),
 941150633: (3,{2:3,43:1,1109:1,2467:1}),
 3721309602883: (11,{2:1,3:1,659:1,941150633:1}),
 857048958839290967751563: (2,{2:1,11:1,61:1,171615817:1,3721309602883:1}),
 1892393695141329061629299930404681956499: (3,{2:1,3:1,368005755024041:1,857048958839290967751563:1}),
 122422732926082859654922671097739685129833309: (2,{2:2,3:3,599:1,1892393695141329061629299930404681956499:1}),
 6365982112156308702055978897082463626751332069: (2,{2:2,13:1,122422732926082859654922671097739685129833309:1}),
}
@cache
def prime(n):
    assert n >= 2
    if n < 10**6:
        return all(n%d for d in range(2,isqrt(n)+1))
    a, fac = CERT[n]
    assert prod(p**e for p,e in fac.items()) == n-1
    assert all(prime(p) for p in fac)
    assert pow(a,n-1,n)==1
    assert all(gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in fac)
    return True

def det(a):
    a=[row[:] for row in a]; d=1; sign=1
    for k in range(len(a)-1):
        if a[k][k]==0:
            i=next((i for i in range(k+1,len(a)) if a[i][k]),None)
            if i is None:return 0
            a[k],a[i]=a[i],a[k];sign=-sign
        pivot=a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                v,r=divmod(a[i][j]*pivot-a[i][k]*a[k][j],d)
                assert r==0
                a[i][j]=v
            a[i][k]=0
        d=pivot
    return sign*a[-1][-1]

FACTORS={11:([683,152204631679,442897882861745106867905569451],[97,863]),
         13:([120602994207489750269,6365982112156308702055978897082463626751332069],[29,43,919])}
# q -> (p, top exponent, band size), including all exceptional q<=m.
W={11:{3:(5,2,1),7:(43,1,1),11:(43,1,2),683:(19,3,1),863:(17,3,1),152204631679:(3,25,1),442897882861745106867905569451:(41,19,1)},
   13:{5:(41,1,1),13:(61,1,2),29:(3,5,1),120602994207489750269:(3,44,1),6365982112156308702055978897082463626751332069:(3,98,1)}}

def main():
    for m,(rf,yf) in FACTORS.items():
        L=lcm(*range(1,m+1)); h=[L//m]+[L//j for j in range(1,m)]
        Y=sum(h); full=det([[h[(i-j)%m] for j in range(m)] for i in range(m)])
        assert Y==prod(yf) and full==Y*prod(rf)
        assert all(prime(q) for q in rf+yf)
        small={q for q in range(2,m+1) if prime(q) and m*q%4==1}
        exc=small|{q for q in rf+yf if q>m and m*q%4==1}
        assert exc==set(W[m])
        for q,(p,e,b) in W[m].items():
            n=m*q; P=p**e
            assert prime(p) and n%p and P<=n<p*P and n//P==b
            if b==1:u=n%p
            else:
                assert b==2 and p>3
                u=n*(pow(2,n,p)+1)*pow(3,-1,p)%p
            assert pow(u,(p-1)//2,p)==p-1
            print(m,q,p,e,b,u)
        print('m, L, R, Y:',m,L,prod(rf),Y)
    print('PASS: complete factorizations, recursive primality and all 12 exceptional degrees')
if __name__=='__main__':main()
