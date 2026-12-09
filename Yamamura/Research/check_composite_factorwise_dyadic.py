import sys
import sympy as sp
from math import gcd, lcm
x=sp.Symbol('x')
def squarefree(n):
    return sp.mobius(n)!=0

def formula(n,d):
    M=1<<(n.bit_length()-1)
    b=4*(n-M)//M
    r=(3,7,1,5)[b]
    return (r**int(squarefree(d))*5**int(b<3 and d%3==0 and squarefree(d//3)))%8

def actual(n,d):
    M=1<<(n.bit_length()-1)
    coeff=[0]*d
    coeff[0]=M%8
    for k in range(1,n+1):
        g=gcd(M,k)
        coeff[k%d]=(coeff[k%d]+(M//g)*pow(k//g,-1,8))%8
    P=sp.Poly.from_list(coeff[::-1],x,domain=sp.ZZ)
    C=sp.Poly(sp.cyclotomic_poly(d,x),x,domain=sp.ZZ)
    return int(C.resultant(P))%8

def main(limit):
    checks=0
    for n in range(9,limit+1,2):
        prod=1
        for d in sp.divisors(n)[1:]:
            a=actual(n,d); b=formula(n,d)
            assert a==b,(n,d,a,b)
            checks+=1;prod=prod*a%8
        M=1<<(n.bit_length()-1)
        assert prod==(3,7,1,5)[4*(n-M)//M]
    print(f'{checks} independent integer-resultant comparisons, odd n=9..{limit}; all matched')
    for n in (225,441,729,2025,3249):
        M=1<<(n.bit_length()-1)
        if 3*M<=2*n and 4*n<7*M:
            print(n,[d for d in sp.divisors(n)[1:] if formula(n,d)==5])

def check_441():
    n,p=441,43
    L=lcm(*range(1,n+1));mod=p*p
    expected={3:573,7:757,9:1107,21:1290,49:1092,63:1348,147:1457,441:733}
    for d,target in expected.items():
        c=[0]*d;c[0]=L%mod
        for k in range(1,n+1):c[k%d]=(c[k%d]+L//k)%mod
        C=sp.Poly(sp.cyclotomic_poly(d,x),x,domain=sp.ZZ)
        P=sp.Poly.from_list(c[::-1],x,domain=sp.ZZ)
        residue=int(C.resultant(P))%mod
        assert residue==target,(d,residue,target)
        assert (residue%p==0)==(d==21)
        assert residue!=0
    print('n=441, p=43: exactly d=21 has valuation 1; all seven other factors are units')
if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 257)
    check_441()
