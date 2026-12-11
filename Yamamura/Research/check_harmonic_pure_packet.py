"""Independent exact resultant checks for pure prime-power layers."""
from fractions import Fraction
from math import lcm
from sympy import Poly, symbols, resultant, cyclotomic_poly, divisors

X = symbols("X")


def vp(x, q):
    assert x
    if isinstance(x, Fraction):
        return vp(x.numerator, q) - vp(x.denominator, q)
    n = 0
    while x % q == 0:
        n += 1
        x //= q
    return n


def exact_controls():
    comparisons = base = shifted = depth_two = 0
    for q, J, seeds in [(5, 1, range(1, 5)), (5, 2, range(1, 5)),
                        (7, 1, range(1, 7)), (7, 2, (1, 3, 5, 6)),
                        (11, 1, (1, 4, 7, 9, 10)),
                        (3, 2, (5, 7, 13, 25)), (5, 1, (9, 11, 19, 23))]:
        for m in seeds:
            N = m*q**J
            assert m % q
            e = 0
            while q**(e+1) <= m:
                e += 1
            D = lcm(*range(1, N+1))
            coef = [D] + [D//i for i in range(1, N+1)]
            assert vp(D, q) == J+e
            S = Fraction(sum(coef)*q**(J+e), D)
            H = sum((Fraction(1, i) for i in range(1, m+1)), Fraction())
            H *= q**e
            assert (S-H) == 0 or vp(S-H,q) >= e+min(J, 2)
            for j in range(1, J+1):
                d = q**(j-1)
                B = [0]*(q*d)
                for i,c in enumerate(coef):
                    B[i % len(B)] += c
                phi = Poly.from_dict({(i*d,): 1 for i in range(q)}, X)
                for w in [None, 0, 1, 2, 3, 4, 6]:
                    C = B.copy()
                    # A_N=q^(J+e)/D*B, hence adjust this constant by a q-unit scale.
                    if w is not None:
                        C[0] += q**w*(D//q**(J+e))-sum(C)
                    norm = int(resultant(phi, Poly.from_list(C[::-1], X)))
                    V = vp(sum(C), q)
                    h = J-j+1
                    expected = (q-1)*d*min(V, e+2*h-1) + (d if V >= e+2*h else 0)
                    assert vp(norm, q) == expected, (q, J, m, j, w, vp(norm,q), expected)
                    assert (norm//q**expected) % q == 1, (q,J,m,j,w)
                    comparisons += 1
                    if w is None:
                        base += 1
                        if vp(S,q)==2:
                            depth_two += 1
                    else:
                        shifted += 1
    print(f"{comparisons} exact resultants ({base} actual, {shifted} shifted); "
          f"{depth_two} actual depth-two rows", flush=True)


def reciprocal_controls():
    count = 0
    for q in (3,5,7,11):
        for h in range(1,4):
            modulus=q**h
            for k in range(1,4):
                for m in (1,2,q-1,q+1):
                    for i in (1,q-1,q+1):
                        got=sum(pow(i+t*q**k,-1,modulus) for t in range(m*q**(h-1)))%modulus
                        assert got==m*q**(h-1)*pow(i,-1,modulus)%modulus
                        count+=1
    print(f"{count} exact reciprocal-grouping congruences",flush=True)


def local_square_controls():
    checked=0
    for N in (9,25,49,81,121,169,225):
        D=lcm(*range(1,N+1))
        R=1
        for d in divisors(N)[1:]:
            a=[0]*d
            a[0]=D
            for j in range(1,N+1):
                a[j%d]+=D//j
            R*=int(resultant(Poly(cyclotomic_poly(d,X),X),
                             Poly.from_list(a[::-1],X)))
        for q in (3,5):
            e=vp(R,q)
            val=e+vp(N,q)-(N-1)*vp(D,q)
            unit=(R//q**e)%q
            assert val%2==0 and pow(unit,(q-1)//2,q)==1
            checked+=1
    print(f"{checked} full discriminant local-square controls",flush=True)


if __name__ == "__main__":
    reciprocal_controls()
    exact_controls()
    local_square_controls()
