"""Independent prime-field products for the 24 positive shallow odd-square centers."""
from math import isqrt
from flint import nmod_poly
from sympy import isprime

CENTERS = (
    (109,25),(227,5041),(397,361),(439,225),(1289,225),(7129,9),(8231,1681),
    (10253,841),(10949,6889),(14723,4489),(24029,4489),(24061,19321),
    (25229,729),(29017,3721),(29021,1369),(30869,11025),(41953,32761),
    (43133,10201),(47137,47089),(48197,33489),(49121,24649),(59123,51529),
    (59441,707826025),(64577,42849),
)


def harmonic_mod_p2(m, p):
    assert m < p*p
    a, r = divmod(m, p)
    if a == 0:
        return sum(pow(i, -1, p*p) for i in range(1, r+1)) % (p*p)
    # Sum of full p-unit rows vanishes mod p^2. Compute tail using actual denominators.
    head = sum(pow(i, -1, p**3) for i in range(1, a+1)) % p**3
    assert head % p == 0
    return (head//p + sum(pow(p*a+i, -1, p*p) for i in range(1, r+1))) % (p*p)


def normalized_regular_product(m, p):
    b = m
    while b >= p:
        b //= p
    x = nmod_poly([0, 1], p)
    H = nmod_poly([pow(j, -1, p) for j in range(1,b+1)],p)
    assert H(1) == 0 and H.derivative()(1) != 0
    A, rem = divmod(H,x-1)
    assert not rem and A(1) != 0
    if A.degree() <= 0:
        return pow(int(A[0]),m-1,p)*(m%p)%p
    lc = int(A.leading_coefficient())
    A *= pow(lc,-1,p)
    C, rem = divmod(A-A(1),x-1)
    assert not rem
    inv_x_minus_1 = C * (-pow(int(A(1)),-1,p))
    S = ((x.pow_mod(m,A)-1)*inv_x_minus_1) % A
    assert (S*(x-1)-(x.pow_mod(m,A)-1)) % A == 0
    # deg S_m=m-1 is even. Remove X (res=1) and X-1 (res=m).
    ans = pow(lc,m-1,p) * int(A.resultant(S)) * (m % p) % p
    if m <= 50_000:
        # Ordinary full resultant without quotient shortcut.
        original = H*x
        full = nmod_poly([1]*m,p)
        assert int(full.resultant(original)) == ans
    return ans


def q3(n):
    d=2**(n.bit_length()-1)
    return 6*d<=4*n<7*d


def main():
    seen = (0,0,0)
    for p,m in CENTERS:
        assert isprime(p) and m%2 and isqrt(m)**2==m and m%p
        h = harmonic_mod_p2(m,p)
        assert h%p==0 and h!=0
        u = normalized_regular_product(m,p)
        sign = pow(u,(p-1)//2,p)
        assert sign in (0,1,p-1)
        i=(0 if sign==0 else 1 if sign==1 else 2)
        seen=tuple(v+(j==i) for j,v in enumerate(seen))
        # No large real logarithms are used for the Q3 anchor.
        exponents=[a for a in range(1,30) if q3(m*p**(2*a))]
        assert exponents
        a=exponents[0]
        print(p,m,h,u,sign,a,m*p**(2*a),flush=True)
        if (p,m)==(397,361):
            assert (h,u,sign)==(22232,358,396)
    print("singular, unit squares, unit nonsquares =", seen)


if __name__ == "__main__":
    main()
