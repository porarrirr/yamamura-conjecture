from math import gcd, log
from sympy import factorint, isprime, primerange, Poly, symbols


def pair(r):
    p = next(int(p) for p in factorint((2**r+1)//3) if p % 4 == 3)
    assert isprime(p) and p > 3 and p % r == 1 and pow(-2,r,p)==1
    assert (-2)%p != 1
    return p


def chi(x,p):
    v=pow(x%p,(p-1)//2,p)
    return -1 if v==p-1 else v


def unit(c,h,t,r,p):
    return chi(c*(1-pow(-2,(c*pow(t,2*h,r))%r,p))*pow(3,-1,p),p)


def band(n,p):
    q=p
    while q*p<=n:
        q*=p
    return q if 2*q<=n<3*q else 0


def direct(n,p,q):
    # Independently reduce the actual degree-n polynomial q F_n over F_p.
    x=symbols('x')
    a={ (0,):q%p }
    for k in range(1,n+1):
        u=k; v=1
        while u%p==0:
            u//=p; v*=p
        a[(k,)]=(q//v)*pow(u,-1,p)%p
    A=Poly.from_dict(a,x,modulus=p)
    G=Poly.from_list([1]*n,x,modulus=p)
    return int(G.resultant(A))%p


def main():
    pairs={r:pair(r) for r in (5,13,17,29,37,41)}
    checked=0
    for c,h in ((1,1),(5,1),(9,2),(13,3)):
        for r,p in pairs.items():
            if (r-1)%(4*h) or c%r==0 or c%p==0: continue
            vals=[unit(c,h,t,r,p) for t in range(1,r)]
            assert vals.count(1)==vals.count(-1)==(r-1)//2
            checked+=r-1
    direct_count=0
    for c in (1,5,9):
        for ell in primerange(3,25):
            n=c*int(ell)**2
            if n>600: continue
            for r,p in pairs.items():
                q=band(n,p)
                if not q or n%p==0 or c%r==0 or c%p==0: continue
                expected=pow(2,-(n-1),p)*(1-pow(-2,n,p))*pow(3,-1,p)%p
                observed=direct(n,p,q)
                assert observed==expected,(n,p,q,observed,expected)
                assert chi(n*observed,p)==unit(c,1,int(ell),r,p)
                direct_count+=1
    print('pairs',pairs,'residue checks',checked,'direct resultants',direct_count)
    for a,M in ((1,2),(1,4),(3,4),(2,5)):
        total=good=0.; count=0; certified=0
        for ell in primerange(3,100001):
            if ell%M!=a: continue
            count+=1; w=log(ell)/ell; total+=w
            if any(gcd(r,M)==1 and ell!=p and band(ell*ell,p) and unit(1,1,ell,r,p)==-1 for r,p in pairs.items()):
                good+=w; certified+=1
        print(f'{a=} {M=} {count=} {certified=} weighted={good/total:.6f}')


if __name__=='__main__': main()
