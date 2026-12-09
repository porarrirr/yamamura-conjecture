"""Exact arithmetic controls, not a p-adic splitting-field or Lean verification."""
from math import isqrt
from fractions import Fraction


def vp(n, p):
    assert n
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p)+1))


def lift(a, p, n, k):
    z, m = a, p
    for _ in range(1, k):
        q = ((pow(z, n, m*p)-1)//m) % p
        z += m*((-q*pow(n*pow(z,n-1,p),-1,p)) % p)
        m *= p
    assert pow(z,n,m) == 1
    return z


def critical_value(n,p,a,depth):
    assert prime(p) and n % p and a != 1 and pow(a,n,p)==1
    e=0
    while p**(e+1)<=n: e+=1
    k=e+depth+1; M=p**k
    z=lift(a,p,n,k); q=p**e
    value=q; power=1
    for j in range(1,n+1):
        t=vp(j,p); power=power*z%M
        value=(value+p**(e-t)*pow(j//p**t,-1,M)*power)%M
    assert value and vp(value,p)==e+depth
    a2=n*pow(2*a*(a-1),-1,p)%p
    assert a2!=0
    # After T = p^(depth/2)Y, the reduced polynomial is c+a2 Y^2.
    # Verify the universal strict coefficient bound for each j>=3.
    for j in range(3,n+1):
        assert Fraction((j-2)*depth,2)>vp(j,p)
    print(f'n={n}, p={p}, e={e}, a={a}, z={z}, scaled value={value}, modulus={M}, depth={depth}, a2 mod p={a2}')
    return e


if __name__=='__main__':
    assert critical_value(49,88725463,63470053,1)==0 # #237 control, hard quarter
    assert critical_value(875,11,3,1)==2 # higher exponent, not square
    assert critical_value(7533,13,9,1)==3 # higher exponent, not square
    # Check the valuation inequality and the even-depth odd-degree shift.
    for p in (3,5,7,11,13,19,31,101):
        delta=Fraction(1,p-2)
        h=3 if p==3 else 1
        c=Fraction(8 if p==3 else 4,p)
        assert 2*delta<c<h and (c*p).denominator==1 and int(c*p)%2==0
        for j in range(3,10001):
            assert (j-2)*delta>=vp(j,p)
    print('PASS: three exact depth controls and 79,984 coefficient-bound checks')
