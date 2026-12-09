"""Exact finite controls for prime-square q^5 coherence and lifted class budgets."""
from math import lcm
from sympy import cyclotomic_poly, divisors, primerange, resultant, symbols, totient

x = symbols('x')

def actual_mod(q, d, m):
    n = q*q
    L = lcm(*range(1, n+1))
    c = [0]*d
    c[0] = L % m
    for j in range(1, n+1):
        c[j % d] = (c[j % d]+L//j) % m
    return int(resultant(cyclotomic_poly(d, x), sum(a*x**j for j, a in enumerate(c)), x)) % m

def ell(q, v):
    m = q**3
    r = pow(v, q-1, q**5)
    assert r % q**2 == 1
    t = (r-1)//q**2
    return (t-q*q*t*t*pow(2,-1,m)) % m

def order(q, p):
    a, b = p % q, 1
    while a != 1:
        a, b = a*p % q, b+1
    return b

def main():
    norms = logs = counts = 0
    for q in primerange(5,20):
        m = q**5
        u = lcm(*range(1,q*q+1))//q**2
        H = sum(pow(i,-1,m) for i in range(1,q)) % m
        assert H % q**2 == 0
        R, S = actual_mod(q,q,m), actual_mod(q,q*q,m)
        assert R % q**4 == pow(u,q-1,q**4)*(1+q*q*(q-1)+q*(q-1)*H) % q**4
        assert S == pow(u,q*(q-1),m)*(1+q**3*(q-1)-q*q*H) % m
        assert S == pow(R,q,m)
        a = (pow(u,q-1,q**4)-1)//q
        z = q**3
        Lq = (a-q*a*a*pow(2,-1,z)+q*q*a**3*pow(3,-1,z)) % z
        assert ell(q,S) == (q-1)*(Lq+q*(q-1)-H) % z
        if q in (5,11):
            assert a % q == 0 and ell(q,S) % q == 0 and ell(q,S) % q**2 != 0
        norms += 1
        for i in range(12):
            for j in range(12):
                v, w = 1+q*q*i, 1+q*q*j
                assert ell(q,v*w) == (ell(q,v)+ell(q,w)) % z
                for depth in (1,2,3):
                    assert (ell(q,v) % q**depth == 0) == (pow(v,q-1,q**(depth+2)) == 1)
                logs += 1
    for q in primerange(5,70):
        M = q*q
        h = q-1
        while h % 2 == 0:
            h //= 2
        for k in (1,2,5,10):
            X = k*M
            primes = list(primerange(M+1,X+1))
            for B in divisors(h):
                B = int(B)
                t = sum(1 for p in primes if p*B <= X and pow(p,B,M)==1 and order(q,p)==B)
                assert t <= int(totient(B))*(X//(B*M))
                counts += 1
    print(f'PASS: {norms} actual norm pairs; {logs} additive log pairs (three depth checks each); {counts} lifted class budgets.')

if __name__ == '__main__':
    main()
