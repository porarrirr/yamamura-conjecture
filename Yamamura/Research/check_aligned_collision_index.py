from itertools import product
from math import isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def counts(q, p, z):
    n = q*q
    assert prime(q) and prime(p) and p > n
    assert pow(z,n,p)==1 and pow(z,q,p)!=1
    coeff = [1]+[pow(j,-1,p) for j in range(1,n+1)]
    def eval_at(k):
        x=pow(z,k,p); a=0
        for c in reversed(coeff): a=(a*x+c)%p
        return a
    v=[eval_at(k) for k in range(n)]
    lo=[k for k in range(1,n//2+1) if k%q==0]
    hi=[k for k in range(1,n//2+1) if k%q!=0]
    ordinary=real=aligned=0
    for i,j in product(lo,hi):
        x=(v[i],v[-i]); y=(v[j],v[-j])
        c=sum(a==b for a,b in product(x,y))
        r=x[0]*x[1]%p==y[0]*y[1]%p
        ordinary+=c; real+=r; aligned+=bool(c and r)
    return ordinary,real,aligned,sum(v[k]==0 for k in range(1,n))


def main():
    for a,b,c,d in product(range(8),repeat=4):
        assert min(a+b,c+d)<=sum(min(x,y) for x,y in product((a,b),(c,d)))
    rows=[(5,601,128,(1,0,0,0)),(7,491,42,(1,0,0,0)),(29,10093,4096,(4,1,0,0)),(29,33641,9880,(1,1,0,0)),(5,701,124,(0,1,0,0))]
    for q,p,z,expected in rows:
        actual=counts(q,p,z)
        assert actual==expected,(q,p,actual,expected)
        print(q,p,actual)
    print('PASS: 4096 valuation inequalities and 5 actual harmonic rows')


if __name__=='__main__':main()
