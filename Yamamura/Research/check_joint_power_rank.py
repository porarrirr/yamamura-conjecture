from math import gcd, lcm
import sympy as S

X = S.Symbol('X')

def main():
    pairs = []
    for f in range(1, 60, 2):
        for d in S.divisors(gcd(2**f-1, 3**f-1)):
            if d > 1 and int(S.totient(d)) % f == 0:
                pairs.append((f, int(d)))
    assert pairs == [(11,23),(23,47),(35,71),(43,431)]
    checks = refined = 0
    for m in range(2, 61):
        active = [(f,d) for f,d in pairs if f < m]
        if not active:
            continue
        L = lcm(*range(1,m+1))
        P = S.Poly.from_list([L//j for j in range(m,0,-1)], X, domain='ZZ')
        a = int(P.resultant(P.compose(S.Poly(X**2,X))))
        b = int(P.resultant(P.compose(S.Poly(X**3,X))))
        assert a and b
        g = gcd(a,b)
        for j in range(2,m+1):
            while g % j == 0:
                g //= j
        for f,d in active:
            checks += 1
            if g < (m+1)**f:
                continue
            refined += 1
            C = S.Poly(S.cyclotomic_poly(d,X),X,domain='ZZ')
            h = gcd(g,int(P.resultant(C)))
            assert h == 1, (m,f,d,h)
    assert (checks,refined) == (128,17)
    print('PASS: 128 orbit/band checks; 17 cyclotomic refinements')

    q,n,p,m = 47,2209,79,27
    assert S.isprime(p) and n == q*q and n//p == m
    f = int(S.n_order(p,q))
    assert f == 23 and {2,3} <= {pow(p,j,q) for j in range(f)}
    assert int(S.n_order(p,n)) == 1081
    H = S.Poly.from_list([pow(j,-1,p) for j in range(m,0,-1)]+[0],X,modulus=p)
    one = S.Poly(1,X,modulus=p); zero = S.Poly(0,X,modulus=p)
    x = S.Poly(X,X,modulus=p)
    def mul(a,b): return (a*b)%H
    def add(a,b): return (a+b)%H
    def geometric(k):
        if not k: return one,zero
        u,v = geometric(k//2)
        U,V = mul(u,u),mul(v,add(one,u))
        return (mul(U,x),add(V,U)) if k%2 else (U,V)
    _,G = geometric(n)
    R = int(H.resultant(G))*pow(int(H.LC())%p,n-1-G.degree(),p)%p
    assert R == 41 and pow(n*R%p,(p-1)//2,p) == p-1
    # Independent unreduced resultant control.
    direct = S.Poly.from_list([1]*n,X,modulus=p)
    assert int(direct.resultant(H))%p == R
    print('PASS: n=2209 p=79, resultant 41, negative character')

if __name__ == '__main__':
    main()
