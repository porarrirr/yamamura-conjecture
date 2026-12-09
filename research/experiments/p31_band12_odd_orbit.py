"""Verify the degree-11 singular orbit in the twelfth 31-adic band."""
import eleven_hensel_orbits as arithmetic

P, M, D = 31, 12, 11
T = 12704238448202415
TAIL_DESC = (
    751837094836227010, 284066255892095325, 609272472238137795,
    317363330596871711, 397114974247767570, 482272847413187321,
    708854126855452738, 392040308752402529, 236729069142704403,
    480083117087390476, 545803524132317540,
)


def check():
    arithmetic.P = P
    tail = list(reversed(TAIL_DESC))
    assert len(tail) == D
    modulus = P**2
    one, x = [1] + [0] * (D - 1), [0, 1] + [0] * (D - 2)
    assert arithmetic.powers_and_sum(T, tail, P ** (D + 1)) == (one, [0] * D)
    assert arithmetic.powers_and_sum(P**D, tail, modulus)[0] == x
    band = [M * pow(j, -1, P) % P for j in range(1, M)]
    assert [u % P for u in tail] == band
    for a in range(D):
        w = arithmetic.powers_and_sum(P**a, tail, modulus)[0]
        for first in (0, 1):
            v, r = one, [P * first] + [0] * (D - 1)
            for j in range(1, (M + 1) * P):
                v = arithmetic.mul(v, w, tail, modulus)
                c = (pow(j // P, -1, modulus) if j % P == 0
                     else P * pow(j, -1, modulus))
                r = [(u + c * q) % modulus for u, q in zip(r, v)]
                if j >= M * P:
                    assert all(u % P == 0 for u in r)
                    assert arithmetic.coprime(band + [1], [u // P for u in r])
    s, e, k = 88929669137416905, 22, 112
    n = s * s
    assert s % 2 and s % P and n % T == 0
    assert M * P**e <= n < (M + 1) * P**e
    assert 6 * 2**k <= 4 * n < 7 * 2**k
    print(f"p={P}, band={M}: {2 * D * P} checked cells; third-quartile n={n}")


if __name__ == "__main__":
    check()
