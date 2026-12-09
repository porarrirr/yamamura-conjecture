"""Exact arithmetic for p=71 band 3; no full norm or floating point."""
from math import isqrt
P = 71
MOD = P**3


def tables(r):
    z = pow(r, P**2, MOD)
    assert z % P == r and pow(z, P, MOD) == z
    a = sum(pow(z, j, MOD)*pow(j, -1, MOD) for j in (1, 2, 3)) % MOD
    pref = [0]
    w = 1
    for b in range(1, 4*P*P):
        w = w*z % MOD
        pref.append((pref[-1] + (w*pow(b, -1, MOD) if b % P else 0)) % MOD)
    vals = [[(a+P*pref[3*P+t]+P**2*pref[3*P*P+P*t+u]) % MOD
             for u in range(P)] for t in range(P)]
    assert all(v % P == 0 for row in vals for v in row)
    return vals


def direct(n, r):
    """Independent denominator-stratum evaluation, e>=3."""
    e = 0
    while P**(e+1) <= n:
        e += 1
    assert e >= 3
    z = pow(r, P**2, MOD)
    out = 0
    for k in range(1, n//P**(e-2)+1):
        j = k
        v = 0
        while j % P == 0:
            j //= P
            v += 1
        out += P**(2-v)*pow(z, k*P**(e-2), MOD)*pow(j, -1, MOD)
    return out % MOD


def main():
    assert all(P % d for d in range(2, isqrt(P)+1))
    # 6 H_3(X) = X(6+3X+2X^2) = 2X(X-5)(X-29) mod 71.
    assert (-2*(5+29)) % P == 3 and 2*5*29 % P == 6
    assert pow(5,5,P)==1 and 5!=1
    assert pow(29,35,P)==1 and pow(29,5,P)!=1 and pow(29,7,P)!=1
    a,b = tables(5),tables(29)
    assert all(v % P**2 != 0 for row in a for v in row)
    assert all((v % P**2 == 0) == (t == 38) for t,row in enumerate(b) for v in row)
    assert all((v == 0) == (t == 38 and u == 64) for t,row in enumerate(b) for u,v in enumerate(row))
    cases = [(0,0),(37,70),(38,0),(38,63),(38,64),(38,65),(70,70)]
    for t,u in cases:
        n = 3*P**3+t*P**2+u*P
        assert direct(n,5)==a[t][u] and direct(n,29)==b[t][u]
    for s in (673015,240856171465):
        n=s*s; k=n.bit_length()-1
        assert 3*2**(k-1)<=n<7*2**(k-2)
        assert s%35==0 and s%2==1 and s%P!=0
        e=0
        while P**(e+1)<=n:e+=1
        m=n//P**e;t=n//P**(e-1)%P;u=n//P**(e-2)%P
        assert (m,t)==(3,38) and u!=64
        assert direct(n,5)==a[t][u] and direct(n,29)==b[t][u]
        print(f's={s}, n={n}, e={e}, t={t}, u={u}: v71(R5)=1, v71(R35)=2')
    print('PASS: 10082 digit cells; 18 independent stratum sums')


if __name__ == '__main__':main()
