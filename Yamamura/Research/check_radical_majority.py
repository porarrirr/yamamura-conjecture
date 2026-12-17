"""Exact radical block checks. CPython 3.12 and python-flint 0.9.0."""
from math import gcd, lcm, prod, isqrt
from flint import fmpz as Z, fmpz_poly as Poly, nmod_poly


def factors(m):
    out = {}
    i = 2
    while i*i <= m:
        while m % i == 0:
            out[i] = out.get(i, 0) + 1
            m //= i
        i += 1
    if m > 1:
        out[m] = 1
    return out


def groups(m):
    divisors = [1]
    for p,e in factors(m).items():
        divisors = [d*p**i for d in divisors for i in range(2*e+1)]
    blocks = {}
    for d in sorted(divisors)[1:]:
        blocks.setdefault(prod(factors(d)), []).append(d)
    return blocks


def jet(m, d, q):
    # Compute the constant and linear terms in Z[X]/Phi_d of
    # prod X^(-aM) (A(X^a)+T), a running through one half of the units.
    n = m*m
    M = 1 << (n.bit_length()-1)
    L = Z(lcm(*range(1,n+1)))
    phi = Poly.cyclotomic(d)
    coeff = [Z(0)] * d
    for k in range(n+1):
        coeff[(k-M) % d] += L // max(1,k)
    pairs = []
    for a in range(1,d):
        if gcd(a,d) > 1 or Z(a).jacobi(q) != 1:
            continue
        inv = pow(a,-1,d)
        A = Poly([coeff[(inv*i)%d] for i in range(d)]) % phi
        pairs.append((A, Poly([0,1])**((-a*M)%d) % phi))
    assert 2*len(pairs) == phi.degree()
    while len(pairs) > 1:
        nxt = []
        for i in range(0,len(pairs)-1,2):
            x,y = pairs[i]
            z,w = pairs[i+1]
            nxt.append((x*z % phi, (x*w+y*z) % phi))
        pairs = nxt + (pairs[-1:] if len(pairs)%2 else [])
    A,H = pairs[0]
    W = A * Poly([A[0]] + [A[d-i] for i in range(1,d)]) % phi
    delta = Poly([Z(a).jacobi(q) for a in range(q)]).inflate(d//q) % phi
    assert (delta**2 + q) % phi == 0
    Y,rem = divmod(A[delta.degree()],delta.leading_coefficient())
    X = A[0] - Y*delta[0]
    assert rem == 0 and A == delta*Y+X
    assert W == X*X+q*Y*Y and W[0] > 0
    J = H*(2*X-A)+A*Poly([H[0]] + [H[d-i] for i in range(1,d)])
    J %= phi
    assert J.degree() <= 0
    return X,Y,W[0],J[0]


def check(m):
    n = m*m
    M = 1 << (n.bit_length()-1)
    assert 6*M < 4*n < 7*M
    data = {}
    W,J = Z(1),Z(0)
    for r,ds in groups(m).items():
        for q in factors(r):
            assert q%4 == 3
            X,Y,R,K = Z(1),Z(0),Z(1),Z(0)
            for d in ds:
                x,y,N,A = jet(m,d,q)
                X,Y = X*x-q*Y*y,X*y+Y*x
                R,K = R*N,K*N+R*A
            assert R == X*X+q*Y*Y
            assert X%2 == 1 and not Y%2 and (X+Y)%4 == 3
            assert data.setdefault(r,{}).setdefault("value",(R,K)) == (R,K)
            data[r][q] = X,Y
        W,J = W*R,J*R+W*K
    assert W.gcd(J) == 1
    result = []
    for r,info in data.items():
        R,_ = info["value"]
        for q in factors(r):
            X,Y = info[q]
            c = X.gcd(Y)
            T = R//(c*c)
            G = T.gcd(W//R)
            assert c == G == 1 and X.jacobi(q) == 1
            a = 2*abs(X//c)
            assert Z(q).jacobi(c)*a.jacobi(T) == -1
            assert Z(q).jacobi(c)*a.jacobi(G) == 1
            assert a.jacobi(T//G) == -1
            result.append((r,q,int(X%4),int(T%8)))
    print("exact",m,W.bit_length(),W.gcd(J),result)


def dyadic_real(m,q,switch=None):
    # Check the paired real norm directly in each cyclotomic quotient.
    n = m*m
    M = 1 << (n.bit_length()-1)
    assert 6*M < 4*n < 7*M and q%24 == 17 and m%q == 0
    assert all(e==1 for e in factors(q).values())
    count = 0
    for r,ds in groups(m).items():
        if r%q:
            continue
        total, period = 1, 0
        for d in ds:
            h = Poly.cyclotomic(d)
            phi = nmod_poly([int(a)%8 for a in h],8)
            generator = sum(d//(p**e) for p,e in factors(d).items()) % d
            assert gcd(generator,d) == 1
            w = [0]*d
            w[0] = 1
            for a in range(1,d):
                if gcd(a,d) == 1 and Z(a).jacobi(q) == (-1 if d == switch else 1):
                    for k in (3,4):
                        j = (M//4 * a*k*generator) % d
                        w[j] ^= 4
            rem = nmod_poly(w,8) % phi
            # A single conductor can carry a nonrational Gaussian period.
            # Express it in the common basis 1, eta at the standard q-th root.
            if rem.degree() > 0:
                eta4 = [0]*d
                for j in range(1,q):
                    if Z(j).jacobi(q) == 1:
                        eta4[(d//q)*j] = 4
                rem = (rem - nmod_poly(eta4,8)) % phi
                period ^= 1
            assert rem.degree() == 0 and int(rem[0]) in (1,5)
            total = total*int(rem[0]) % 8
        assert period == 0
        assert total == (1 if switch == 51 and r == 51 else 5)
        count += 1
    print("real mod 8",m,q,count,switch)


def ramified():
    # The r=3 block at m=117. Here H_2(1)=0 mod 3.
    m,p,prec = 117,3,12
    n = m*m
    mod = p**prec
    assert n//6561 == 2 and factors(m)[p] == 2
    assert 6*8192 < 4*n < 7*8192
    L = Z(lcm(*range(1,n+1)))
    A = [int((L//max(1,k)) % mod) for k in range(n+1)]
    R,J = 1,0
    for d in (3,9,27,81):
        coeff = [0]*d
        for k,c in enumerate(A):
            coeff[k%d] = (coeff[k%d]+c)%mod
        phi = nmod_poly([int(a)%mod for a in Poly.cyclotomic(d)],mod)
        P = nmod_poly([1],mod)
        Q = nmod_poly([],mod)
        for a in range(1,d):
            if a%3:
                u = nmod_poly([coeff[(a*i)%d] for i in range(d)],mod)
                P,Q = P*u % phi, (Q*u+P) % phi
        assert P.degree() <= 0 and Q.degree() <= 0 and int(P[0])%p == 0
        R,J = R*int(P[0]) % mod, (J*int(P[0])+R*int(Q[0])) % mod
    assert R % p**4 == 0 and J % p**3 == 0
    print("ramified mod",mod,"block",R,"linear",J)


def path_case(m,path):
    n = m*m
    M = 1 << (n.bit_length()-1)
    D = prod(path)
    assert 6*M < 4*n < 7*M and m%D == 0 and D%24 == 17
    assert path[0]%24 == 5 and path[-1]%24 == 13
    assert all(p%24 == 1 for p in path[1:-1])
    for i,p in enumerate(path):
        assert factors(p) == {p:1}
        for j,q in enumerate(path[:i]):
            assert (Z(p).jacobi(q) == -1) == (j+1 == i)
    # Exhaust the rational squarefree multipliers allowed by the local signs.
    good = []
    for mask in range(2**len(path)):
        g = prod(p for i,p in enumerate(path) if (mask>>i)&1)
        if all(Z(g if g%p else D//g).jacobi(p) == 1 for p in path):
            good.append(g)
    assert good == [1,D]
    print("path",m,path,good)


if __name__ == "__main__":
    ramified()
    for m in (7,21):
        check(m)
    for m in range(5,201,2):
        M = 1 << ((m*m).bit_length()-1)
        if 6*M < 4*m*m < 7*M:
            for q in factors(m):
                if q%24 == 17:
                    dyadic_real(m,q)
    path_case(325,[5,13])
    dyadic_real(325,65)
    dyadic_real(459,17)
    dyadic_real(459,17,switch=51)
    path_case(58865,[5,193,61])
