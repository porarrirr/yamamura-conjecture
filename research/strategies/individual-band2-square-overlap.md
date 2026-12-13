# Layerwise second-band test and a certified finite interval for odd squares

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
(`odd-prime-witness` remains open), #882, and
[`OddSquareReduction`](../../Yamamura/Research/OddSquareReduction.lean).
The proof below separates a bounded exact computation from the pointwise
problem for all residual roots. It does not use GRH.

## A single conductor when the overlap is square

Let $n=q^2$ for an odd prime $q$, $L$ the common denominator,
$A=L F_n$, and $R_d=\operatorname{Res}(\Phi_d,A)$ for $d=q,q^2$.
Write the two positive factors as $a^2r,b^2s$ and $D=\gcd(r,s)$.
If $D$ is a square and $R_qR_{q^2}$ is a square, then each
individual $R_d$ is a square: cancel $D$ and use coprimality of
$r/D$ and $s/D$. In particular an individual nonsquare suffices
when $D=1$. It does not suffice for arbitrary nonsquare $D$.

For prime $p\ge3$, if $2p^e\le n<3p^e$ with $e>0$, the
[checked second-band reduction](../../Yamamura/Research/SecondBandCoefficients.lean)
says that $A$ reduces to $(cX(X+2))^{p^e}$ for a unit $c\in\mathbf F_p$.
Monicity of $\Phi_d$ permits dropping the padded Sylvester degree.
Frobenius fixes the field coefficients, and the even degree and
constant coefficient 1 of $\Phi_d$ give
$$
 R_d \equiv c^{\varphi(d)}\Phi_d(-2)\pmod p .
$$
Thus the individual squareclass test works even at $p=3$, where
division by 3 in the whole-product test would be invalid.
For example, at $p=3$ and $q\equiv2\pmod3$ one has
$\Phi_q(-2)=\Phi_q(1)=q\equiv2\pmod3$. These are Lean theorems in
[`SecondBandSingleConductor.lean`](../../Yamamura/Research/SecondBandSingleConductor.lean).
For $p\ne3$ and odd prime $q$, the lower factor is detected using
$(2^q+1)/3$ modulo $p$, even when the full product is locally square
at that same prime. The argument makes no assertion that a suitable
$p$ always exists for each prescribed $q$.

## Exact bounded result that does not assume square overlap

Using the **whole-product** second-band test, all 5,496,822 odd
strict-Q3 roots $m$ in the contiguous interval
$1,284,239\le m\le50,000,000$ have a witness $p\ge5$ with
$$
       2p\le m^2<3p,\qquad
       \left(\frac{3(2^{m^2}+1)}p\right)=-1 .
$$
This is exactly `OddSquare.Detects m p` with $e=1$, not an
individual-layer test or a statement that $D=1$ was observed.
Together with the existing Lean proofs for $3\le m<1,284,239$
and for degrees outside strict Q3, the exact computation gives
nonsquareness and the symmetric Galois group for **every odd**
$3\le m\le50,000,000$ at degree $m^2$.

The 21 contiguous blocks share a common prime interval in each
block. The [certificate](../../Yamamura/Research/odd_square_band2_50m.txt)
lists 280 primes. The generator checks primality by trial division
against a complete sieve and uses exact Euler tests. The independent
replay enumerates the odd roots from the dyadic boundaries (using
integer square roots), evaluates $2^{m^2}$ by the recurrence for a
quadratic exponent on an odd progression, and uses Jacobi symbols.
Both use ordinary integer arithmetic, not a probable-prime test.
No kernel replay of the entire enumeration is asserted: the wall-to-wall
coverage is an exact C++ certificate with an independent replay,
and the general witness implication is already checked in Lean.

Separately the generator finds, for all 655,118 **prime** roots in
that same strict-Q3 interval, an individual lower nonsquare witness
at a prime where the *whole product* has symbol $+1$. This checks
the square-overlap route independently of the full-product witness,
which is usually at a different prime. It does not claim all those
roots satisfy the residual predicate.

```sh
g++ -O3 -std=c++17 Yamamura/Research/check_individual_band2_range.cpp -o /tmp/gen-band2
/tmp/gen-band2 50000000 --whole-all
/tmp/gen-band2 50000000
g++ -O3 -std=c++17 Yamamura/Research/verify_odd_square_band2_50m.cpp -o /tmp/replay-band2
/tmp/replay-band2 Yamamura/Research/odd_square_band2_50m.txt
```

GCC 14.2.0. No route, target, or final proof is changed.
The main unresolved step is to force a witness or a nonsquare actual
layer for each prescribed root outside the certified window, including
the square-overlap case.
