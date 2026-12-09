from math import comb, isqrt
from sympy import primerange, factorint, divisors, isprime

def valuation(n,p):
    v=0
    while n%p==0:
        n//=p;v+=1
    return v

def phi_pp(q,j):
    x=1<<(q**(j-1))
    return (x**q+1)//(x+1)

def main():
    gaps=0; lifts=0; lower=0
    for q in primerange(3,44):
        for j in range(1,4):
            if q==3 and j==1:continue
            m=(q-1)//2;k=q**(j-1);x=1<<k
            u=phi_pp(q,j)
            assert isqrt(u)**2!=u
            if q==3:assert u%3==0 and u%9!=0 and (u//3)%8==3
            if j>=2:
                den=4**m
                num=sum((-1)**i*comb(2*i,i)*x**(m-i)*4**(m-i) for i in range(m+1))
                assert num%den!=0
                assert (num-1)**2 < u*den**2 < (num+1)**2
            gaps+=1
            if q**j<=49:
                fac=factorint(u)
                r=next(r for r,e in fac.items() if r!=q and e%2)
                assert isprime(r) and r>=2*q**j+1
                assert pow(2,q**j,r)==r-1 and pow(2,q**(j-1),r)!=r-1
                for t in (1,3,5,7,r):
                    s=q**((j+1)//2)*t;n=s*s
                    # Exact valuation via modular powers, avoiding enormous 2**n.
                    e=0;mod=r
                    while pow(2,n,mod)==mod-1:
                        e+=1;mod*=r
                    assert e==fac[r]+2*valuation(s,r)
                    lifts+=1
    for s in (3,5,7,9,11):
        n=s*s;D=1
        for r,e in factorint(((1<<n)+1)//3).items():
            if e%2:D*=r
        bound=1
        for q,a in factorint(s).items():
            for j in range(1,2*a+1):
                if (q,j)!=(3,1):bound*=2*q**j+1
        assert D>=bound>n
        lower+=1
    print(f'PASS: {gaps} exact square gaps, {lifts} independent LTE/order controls, {lower} complete kernel lower-bound controls')
if __name__=='__main__':main()
