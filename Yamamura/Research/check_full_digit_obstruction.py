"""Exact constants and counterexamples to a universal full-digit probe."""
from fractions import Fraction as F
from math import isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def floor_root(n, k):
    lo, hi = 0, 1 << ((n.bit_length()+k-1)//k)
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**k <= n:
            lo = m
        else:
            hi = m
    return lo


def probes(q):
    n=q*q
    k=3
    answers=[]
    while (p := floor_root(n,k)+1) >= 3:
        if (p-1)*p**(k-1)<=n and p%2 and prime(p):
            answers.append((p,k-1,pow(q,(p-1)//2,p)))
        k+=1
    return answers


def bounds(x):
    z=(x-1)/(x+1)
    n=6
    a=2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
    return a, a+2*z**(2*n+1)/((2*n+1)*(1-z*z))


def constants():
    # Elementary binomial-coefficient argument supplies tail <= 1/3.
    s=F(0); count=0
    for p in range(3,1024,2):
        if not prime(p): continue
        count+=1
        k=p.bit_length()-1
        x=2**k
        s+=F(2*p-1,2*p*(p-1))/(F(2*k,3)+F(2*(p-x),p+x))
    assert count==171 and s<F(91,100)
    assert F(91,100)+F(1,3)<F(5,4)
    w3lo=bounds(F(3,2))[0]/bounds(F(3))[1]
    w3hi=bounds(F(3,2))[1]/bounds(F(3))[0]
    w5hi=bounds(F(5,4))[1]/bounds(F(5))[0]
    assert w3lo>F(9,25) and w3hi<F(3,8) and w5hi<F(7,50)
    assert 1-F(5,4)+F(9,25)*(F(5,4)-F(3,8)-F(7,50)) == F(73,5000)
    assert (3-F(5,4))/4==F(7,16)
    print('171 rational log bounds and both density constants passed')


if __name__ == '__main__':
    constants()
    for q,expected,p,e in [
        (58118041, [], 149, 7),
        (58118449, [(150041,2,1)], 337, 6),
    ]:
        n=q*q
        M=1<<(n.bit_length()-1)
        assert prime(q) and 6*M<4*n<7*M
        rows=probes(q)
        assert rows==expected and all(z!=r-1 for r,_,z in rows)
        # Exactly one independent positive witness; not a counterexample.
        assert prime(p) and 2*p**e<=n<3*p**e
        assert pow(3*(pow(2,n,p)+1)%p,(p-1)//2,p)==p-1
        print('q',q,'full digits',rows,'Band-2 witness',p,e)
