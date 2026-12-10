#!/usr/bin/env python3
"""Independent small SymPy checks of the streamed binomial census."""
from argparse import ArgumentParser
from re import findall
from subprocess import check_output

from sympy import Poly, gcd, primerange, resultant, symbols


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("binary")
    args = cli.parse_args()
    X = symbols("x")
    controls, k3, positive, exact = 0, 0, 0, 0
    for n in [7, 9, 21, 27, 49, 63, 81, 147, 189, 441]:
        ps = [
            int(p) for p in primerange(n + 1, 2300)
            if p % 3 == 1 and p % 7 in (1, 2, 4)
        ]
        # Use both splitting types, as well as several different relative
        # time/degree ratios. This is bounded exact regression, not a sieve.
        for p in ps[:15]:
            A = Poly.from_list([pow(k, -1, p) for k in range(n, 0, -1)] + [1], X, modulus=p)
            G = Poly.from_list([1] * n, X, modulus=p)
            expected = gcd(A, G).degree()
            msg = check_output([args.binary, str(n), str(p)], text=True)
            data = dict(findall(r"(\w+)=(\d+)", msg))
            assert int(data["stationary"]) == expected, (n, p, expected, msg)
            k3 += int(data["baseDegree"] == "3")
            positive += int(expected > 0)
            if "oddDiscriminantValuation" in data and n < 100:
                # All denominators and the leading coefficient are units.
                # Use an *integer* resultant with the original coefficient
                # polynomial, not the streamed lift or binomial arithmetic.
                from math import lcm
                D = lcm(*range(1, n + 1))
                A0 = Poly.from_list([D // j for j in range(n, 0, -1)] + [D], X)
                G0 = Poly.from_list([1] * n, X)
                z = abs(int(resultant(G0, A0)))
                assert z
                v = 0
                while z % p == 0:
                    z //= p
                    v += 1
                assert v == int(data["oddDiscriminantValuation"])
                exact += 1
            controls += 1
    assert k3 and controls and positive and exact
    print(f"PASS {controls} direct polynomial GCDs ({k3} cubic base, {positive} positive), {exact} integer valuations")


if __name__ == "__main__":
    main()
