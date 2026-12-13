#!/usr/bin/env python3
"""Exact fully split depth scan. Needs python-flint and SymPy."""
from argparse import ArgumentParser
from flint import nmod_poly
from sympy import isprime, primerange

def inverse_coefficients(n, p):
    inv = [1]*(n+1)
    for j in range(2,n+1):
        inv[j] = (-(p//j)*inv[p%j])%p
    return inv

def contacts(n,p):
    f=nmod_poly(inverse_coefficients(n,p),p)
    m=nmod_poly([-1]+[0]*(n-1)+[1],p)
    return sorted(int(a) for a,b in f.gcd(m).roots() if int(a)!=1)

def lifted_value(n,p,a,k):
    for i in range(1,k):
        m=p**i
        a += m*(-((pow(a,n,m*p)-1)% (m*p)//m)*pow(n*pow(a,n-1,p),-1,p)%p)
    mod=p**k
    assert pow(a,n,mod)==1
    h=0
    for j in range(n,0,-1):
        h=(h+pow(j,-1,mod))*a%mod
    return a,(1+h)%mod

def main():
    pa=ArgumentParser()
    pa.add_argument("--qmax",type=int,default=43)
    pa.add_argument("--kmax",type=int,default=10000)
    args=pa.parse_args()
    for q in primerange(3,args.qmax+1):
        n=q*q
        np=nc=ne=0
        for k in range(2,args.kmax+1,2):
            p=k*n+1
            if not isprime(p):
                continue
            np+=1
            r=contacts(n,p)
            nc+=len(r)
            for a in r:
                if lifted_value(n,p,a,2)[1]==0:
                    ne+=1
                    d=q if pow(a,q,p)==1 else n
                    depth=3
                    while not (data:=lifted_value(n,p,a,depth))[1]:
                        depth+=1
                    print("DEEP",q,p,d,a,depth-1,data,r,flush=True)
        print("q,np,ncontacts,ndeep",q,np,nc,ne,flush=True)

if __name__=="__main__":
    main()
