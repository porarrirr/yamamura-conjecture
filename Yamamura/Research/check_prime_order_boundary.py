"""Exact replay for prime-order rational boundary exclusion."""
from fractions import Fraction
from math import comb,gcd,isqrt,lcm,ceil
from sympy import Poly,Symbol,cyclotomic_poly,isprime,nextprime,primerange,primitive_root


def homogeneous(l,x,b):
    return sum(x**(l-1-i)*b**i for i in range(l))


def const(d):
    return 8*(d+2)**2*4**d


def sqrt_truncation(d,x,b):
    return sum(Fraction(comb(2*j,j),4**j)*x**(d-j)*b**j for j in range(d+1))


def polynomial_controls():
    for d in range(1,25):
        coeff=[Fraction(comb(2*j,j),4**j) for j in range(d+1)]
        E=[1-sum(coeff[j]*coeff[i-j] for j in range(max(0,i-d),min(i,d)+1))
           for i in range(2*d+1)]
        assert E[:d+1]==[0]*(d+1)
        lead=Fraction(2*comb(2*d+2,d+1),4**(d+1))
        assert E[d+1]==lead and lead>=Fraction(2,2*d+3)
        for b in (1,2,11,83):
            for s in (-1,1):
                x=s*(const(d)*b**(d+1)+1)
                Q=homogeneous(2*d+1,x,b)
                Z=sqrt_truncation(d,x,b)
                assert Q!=Z*Z and abs(Q-Z*Z)<abs(Z)/4**d
                assert isqrt(Q)**2!=Q
    return 24*4*2


def lifted_roots(q,l):
    if (q-1)%l:
        return []
    n=q*q
    g=int(primitive_root(n))
    u=pow(g,q*(q-1)//l,n)
    assert u!=1 and pow(u,l,n)==1
    return [pow(u,i,n) for i in range(1,l)]


def cubic_controls():
    count=0
    for q in primerange(5,12000):
        n=q*q
        limit=isqrt((4*q-2)//3)
        for p in lifted_roots(q,3):
            for b in range(1,limit+1):
                a=(b*p+n//2)//n
                x=b*p-a*n
                if gcd(a,b)!=1:
                    continue
                Q=homogeneous(3,x,b)
                assert Q%n==0 and Q%2==1 and Q>=3*n
                assert (2*x+b)**2>=12*n-3*b*b
                count+=1
    return count


def growing_denominators():
    tests=0
    for l in (3,5,7,11,13):
        d=(l-1)//2
        for b0 in (1,3,17):
            goal=(const(d)*(b0+3)**(d+1)+b0+3)**d
            q=int(nextprime(goal))
            while (q-1)%l:
                q=int(nextprime(q))
            n=q*q
            roots=[]
            for A in range(2,500):
                u=pow(A,q*(q-1)//l,n)
                if u!=1:
                    assert pow(u,l,n)==1
                    roots=[pow(u,i,n) for i in range(1,l)]
                    break
            assert len(roots)==l-1
            for p in roots:
                for b in range(b0,b0+4):
                    a=(b*p+n//2)//n
                    if gcd(a,b)!=1:
                        continue
                    x=b*p-a*n
                    value=homogeneous(l,x,b)
                    assert value%n==0
                    assert q*q>(const(d)*b**(d+1)+b)**(l-1)
                    assert value>=l*n and (abs(x)+b)**(l-1)>=l*n
                    tests+=1
    return tests


def generic_runge(f):
    z=Symbol("z")
    A=[int(v) for v in Poly(cyclotomic_poly(f,z),z).all_coeffs()]
    d=(len(A)-1)//2
    R=[Fraction(1)]
    for j in range(1,d+1):
        R.append((Fraction(A[j])-sum(R[i]*R[j-i] for i in range(1,j)))/2)
    E=[A[j]-sum(R[i]*R[j-i] for i in range(max(0,j-d),min(j,d)+1))
       for j in range(2*d+1)]
    assert E[:d+1]==[0]*(d+1)
    r=next(i for i,v in enumerate(E) if v)
    H=sum(map(abs,E))
    D=lcm(*(t.denominator for t in R))
    Tmax=ceil(max(4,2*sum(map(abs,R[1:])),2*H*D,2+H/abs(E[r])))
    for b in (1,7,29):
        for s in (-1,1):
            x=s*(Tmax*b**(d+1)+1)
            V=sum(c*x**(2*d-i)*b**i for i,c in enumerate(A))
            C=sum(c*x**(d-i)*b**i for i,c in enumerate(R))
            assert D*C==int(D*C)
            assert 0<abs(V-C*C)<abs(C)/D
            assert isqrt(V)**2!=V
    return Tmax


def pell_examples():
    x,q=3,1
    found=[]
    for _ in range(16):
        assert x*x-12*q*q==-3
        for z in ((x-1)//2,(-x-1)//2):
            n=q*q
            p=n+z
            if q>3 and p>q and isprime(q) and isprime(p):
                assert p%2==1 and homogeneous(3,z,1)==3*n
                assert pow(p,3,n)==1 and p%n!=1
                K=n.bit_length()-1
                found.append((q,p,z,K,3*(1<<K)<=2*n and 4*n<7*(1<<K)))
        x,q=7*x+24*q,2*x+7*q
    assert found
    return found


if __name__=="__main__":
    print("exact rational square-root controls",polynomial_controls())
    print("primitive cubic rational offsets",cubic_controls())
    print("growing-denominator lifted controls",growing_denominators())
    orders=(3,5,7,9,11,15,21,25,27,35)
    print("generic Runge constants",[(f,generic_runge(f)) for f in orders])
    print("sharp cubic cofactor examples (q,p,offset,K,Q3)",pell_examples())
