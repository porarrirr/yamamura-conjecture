"""Independent exact mod-8 checks of the proposed dyadic-band formula."""
from math import isqrt
from collections import Counter

def formula(n):
    assert n >= 9 and n % 4 == 1
    q = 1 << (n.bit_length()-1)
    band = 4*n//q - 4
    return n * (3,7,1,5)[band] % 8

def coeffs(n):
    a = n.bit_length()-1
    q = 1 << a
    c = [0]*n
    c[0] = q % 8
    for k in range(1,n+1):
        odd = k//(k & -k)
        c[k%n] = (c[k%n] + (q//(k & -k))*pow(odd,-1,8))%8
    return c

def determinant(n):
    c = coeffs(n)
    M = [[(c[(i-j)%n]-c[(n-1-j)%n])%8 for j in range(n-1)] for i in range(n-1)]
    ans=1
    for i in range(n-1):
        j = next(j for j in range(i,n-1) if M[j][i]%2)
        if j!=i:
            M[i],M[j]=M[j],M[i]
            ans=-ans
        p=M[i][i]; ans=ans*p%8
        for j in range(i+1,n-1):
            t=M[j][i]*pow(p,-1,8)%8
            if t:
                for k in range(i+1,n-1): M[j][k]=(M[j][k]-t*M[i][k])%8
    return n*ans%8

if __name__ == '__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--sympy', action='store_true', help='also check exact rational discriminants')
    args=parser.parse_args()
    checked=list(range(9,258,4))
    for n in checked:
        assert determinant(n)==formula(n), n
    print('direct determinant checks',len(checked))
    print('unit distribution',Counter(map(formula,checked)))
    print('square misses',[n for n in checked if isqrt(n)**2==n and formula(n)==1])
    if args.sympy:
        import sympy as s
        x=s.symbols('x')
        checks=0
        for n in range(9,50,4):
            f=1+sum(x**k/s.Integer(k) for k in range(1,n+1))
            a=n.bit_length()-1
            d=s.discriminant(f,x)*2**(a*(n-1))
            num,den=map(int,d.as_numer_denom())
            assert num*pow(den,-1,8)%8==formula(n), n
            checks+=1
        print('exact rational discriminant checks',checks)
