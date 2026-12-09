from math import isqrt
import sys


def normalized(n, p, modulus):
    q = 1
    while q*p <= n:
        q *= p
    a = [q % modulus]
    for k in range(1, n+1):
        d = k
        t = q
        while d % p == 0:
            d //= p
            t //= p
        a.append(t * pow(d, -1, modulus) % modulus)
    return a


def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def resultant(f, g, p):
    f, g = trim(f[:]), trim(g[:])
    acc = 1
    while g:
        m, n = len(f)-1, len(g)-1
        if n == 0:
            return acc * pow(g[0], m, p) % p
        if m < n:
            if m*n % 2:
                acc = -acc
            f, g = g, f
            continue
        r = f[:]
        inv = pow(g[-1], -1, p)
        while r and len(r) >= len(g):
            k = len(r)-len(g)
            c = r[-1]*inv % p
            for j, x in enumerate(g):
                if x:
                    r[k+j] = (r[k+j]-c*x) % p
            trim(r)
        if not r:
            return 0
        acc = acc * pow(g[-1], m-len(r)+1, p) % p
        if m*n % 2:
            acc = -acc
        f, g = g, r
    return 0


def direct_mod8(n):
    a = normalized(n, 2, 8)
    a[0] = (a[0]+a.pop()) % 8
    # multiplication on the full cyclic group ring (not G quotient)
    matrix = [[a[(i-j)%n] for j in range(n)] for i in range(n)]
    det = 1
    for i in range(n):
        k = next((k for k in range(i,n) if matrix[k][i] % 2), None)
        assert k is not None
        if k != i:
            matrix[i],matrix[k] = matrix[k],matrix[i]
            det = -det
        v = matrix[i][i]
        det = det*v % 8
        inv = pow(v,-1,8)
        for j in range(i+1,n):
            c = matrix[j][i]*inv % 8
            if c:
                for k in range(i,n):
                    matrix[j][k] = (matrix[j][k]-c*matrix[i][k]) % 8
    return det*pow(sum(a)%8,-1,8)%8


def band(n,p):
    q=1
    while q*p<=n:
        q*=p
    return n//q


def main():
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 10001
    checks = 0
    hits = []
    for s in range(1,isqrt(limit)+1,2):
        n=s*s
        if n<22 or band(n,11)!=2:
            continue
        r=resultant([1]*n,normalized(n,11,11),11)
        expected=(pow(2,n,11)+1)*pow(3*pow(2,n-1,11),-1,11)%11
        assert r==expected,(n,r,expected)
        checks+=1
        if pow(r,5,11)==10:
            hits.append(n)
        assert (pow(r,5,11)==10)==(s%10 in (3,7))
    dyadic=0
    for n in range(9,130,2):
        q=1<<(n.bit_length()-1)
        if 6*q<=4*n<7*q:
            assert direct_mod8(n)==1,n
            dyadic+=1
    assert 3249 in hits if limit>=3249 else True
    n=3249
    assert 3*2048<2*n and 4*n<7*2048
    for p in (3,5,7):
        assert band(n,p)==1
        assert resultant([1]*n,normalized(n,p,p),p)==1
    print('p=11 direct modular resultants:',checks,'nonresidue witnesses:',len(hits),hits)
    print('dyadic third-band direct mod-8 determinants:',dyadic)
    print('base n=3249: 3,5,7 resultants all 1 mod p; 11 resultant 2 mod 11')


if __name__=='__main__':
    main()
