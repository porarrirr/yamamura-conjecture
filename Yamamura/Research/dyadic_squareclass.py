from collections import Counter
from math import isqrt
import sys


def top_power(n, p):
    q = 1
    while q*p <= n:
        q *= p
    return q


def coeff(k, t):
    v = k & -k
    return (t//v)*pow(k//v, -1, 8) % 8


def band(n):
    t = top_power(n, 2)
    return (4*n)//t - 4


def predicted(n):
    return n * (3, 7, 1, 5)[band(n)] % 8


def det8(a):
    a = [row[:] for row in a]
    z = 1
    for i in range(len(a)):
        j = next((j for j in range(i,len(a)) if a[j][i] % 2), None)
        if j is None:
            raise AssertionError('expected invertible matrix modulo 8')
        if j != i:
            a[i],a[j] = a[j],a[i]
            z = -z
        x=a[i][i]; z=z*x%8; inv=pow(x,-1,8)
        for j in range(i+1,len(a)):
            c=a[j][i]*inv%8
            if c:
                for k in range(i+1,len(a)):
                    a[j][k]=(a[j][k]-c*a[i][k])%8
    return z%8


def direct(n):
    t=top_power(n,2)
    c=[t%8]+[coeff(k,t) for k in range(1,n)]
    c[0]=(c[0]+coeff(n,t))%8
    # Multiplication by t F_n in Z/8[X]/(1+...+X^(n-1)).
    a=[[(c[(i-j)%n]-c[(n-1-j)%n])%8 for j in range(n-1)] for i in range(n-1)]
    return n*det8(a)%8


def main(limit=257):
    assert limit>=9
    checks=Counter()
    for n in range(9,limit+1,4):
        assert direct(n)==predicted(n),(n,direct(n),predicted(n))
        checks[band(n)]+=1
    count=Counter(); sq=Counter()
    for n in range(9,10002,4):
        count[predicted(n)!=1]+=1
        if isqrt(n)**2==n:
            sq[predicted(n)!=1]+=1
    print('exact mod-8 determinant checks by band:',dict(sorted(checks.items())))
    print('degrees 9..10001: nonsquare, inconclusive:',count[True],count[False])
    print('square degrees: nonsquare, inconclusive:',sq[True],sq[False])
    ps=(3,5,7,11,13)
    for m in range(3,1000000,2):
        n=m*m
        if band(n)==2 and all(n<2*top_power(n,p) for p in ps):
            print('simultaneously locally square degree:',n,'root:',m,'top powers:',[top_power(n,p) for p in (2,)+ps]);break
    else: raise AssertionError('example not found in specified range')

if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 257)
