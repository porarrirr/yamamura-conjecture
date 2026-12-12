# Exact angular square condition beyond the two aggregate Hasse signs

Exploration for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1) ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7658825879)),
following [#844](https://github.com/porarrirr/yamamura-conjecture/pull/844).
The complement formula gives both complete collision products
from two scalar first jets. Another refinement gives arbitrary
selected tame products without the even-valuation restriction.
The last test isolates what
the two products do **not** decide: local angular squareness
at every prime of the collision support. No uniform exclusion
for every prescribed degree is claimed.

## Complete collision signs from only two scalar first jets

For the actual strict-Q3 odd square, set \(W=K_0\),
\(J=K_1=[T]\operatorname{Res}(G,A+T)\), and
\(J'=B_1(1)=[T]\operatorname{Res}(G,A+T(1-X))\).
Let \(W_{\rm t}\) be the part of \(W\) prime to \(2n\).
Saturate the support of \(\gcd(W_{\rm t},J)\) inside
\(W_{\rm t}\) to obtain the full tame collision factor
\(W_c\), and put \(W_1=W_{\rm t}/W_c\). Thus \(W_1\)
consists precisely of the tame primes with **one**
geometric contact, with full exponents and no factoring.

At such a prime the unique root is rational over the
residue field. All other weights are units. If the one
depth \(d\) is odd, the ordinary odd-place diagonal formula
gives the first Hasse sign as the quadratic character of
the regular norm unit, namely \(J\bmod p\). To see the
trace determinant factor directly, the sole odd block is
a rational line, and the full unweighted trace determinant
is a square for odd-square \(n\); the unweighted regular
factor is therefore square. For the twist \(1-X\) the same
argument gives \(J'\bmod p\). If \(d\) is even both signs are
positive. Since \(v_p(W_1)=d\), the two aggregate signs of
**all tame singleton places** are exactly
\((J/W_1)\) and \((J'/W_1)\), as Jacobi symbols. At tame
places with no contact both signs are positive.

At a degree prime that is **not** a collider, \(H_b\) has
no root on the tame quotient, by the ramified rank
criterion. The unit shallow transfer of #837 then writes
each form as a unimodular unramified core and hyperbolic
planes with square determinant. The possibly nonsquare
determinant is a *unit*, and both Hasse signs are positive.
Indeed all normalized weights are units; on an identity
pure wild fibre the weight is a rational unit up to a
square, and twisting by \(1-X\) gives the anti-invariant
hyperbolic form. All nonidentity wild fibres have tame
unit values and the square-degree wild cyclic traces
remove hyperbolic planes in numbers divisible by four.
Thus noncolliding degree primes add no extra sign.

The unconditional strict-Q3 odd-prime products of #693 are
\((-1,+1)\). Taking the complement of all the noncolliders
now gives the exact products on **all odd collision primes**,
including the ramified ones:
\[
 \boxed{\quad
    \left(-\left(\frac{J}{W_1}\right),
              \left(\frac{J'}{W_1}\right)\right).
 \quad}
\]
This is an alternative to the general Smith/directional
calculation of #844 specifically for **complete collision
support**. It needs just \(W,J,J'\), not a list of local primes
or their deep valuations, and does not assume any local
determinant is square. A negative singleton symbol in either
slot already makes the simultaneous collision scenario
impossible. The remaining angular-square question is
separate, as below.

The exact degree-25 tests recover \((-1,-1)\) for the singleton
pair of the actual polynomial, hence \((+1,-1)\) for its sole
collision. They give \((+1,+1)\) for the singleton pair of the
exact CRT-shifted benchmark of #695, hence \((-1,+1)\) on its
sole collision. The shifted polynomial is not the actual
harmonic input. The replay computes the directed jet with an
exact rational inverse in the stationary algebra, or equivalently
a trace adjugate, rather than building a large two-variable
polynomial solely for this scalar.

## Unconditional arbitrary-depth aggregate

Use the notation of #844 for an odd-square degree, stationary
resultant \(W=K_0\), and a selected tame odd support \(\mathcal S\).
Let \(W_{\mathcal S}\) be the full part of \(W\) on that support,
\(C_j\) the selected part of the Smith determinantal divisor of
index \(m-j\), and
\[
 M_j=C_{j-1}C_{j+1}/C_j^2,\qquad
 \ell_j=K_j/C_j,\qquad Q_j=B_j/C_j,\qquad
 (-1)^{h_i}=\left(\frac{-1}{C_{i-1}/C_i}\right),\quad
 h=\sum_i h_i .
\]
Here \(C_{m+1}=1\). The new formula, without requiring
\(W_{\mathcal S}\) to be square, is
\[
 \boxed{\quad
 \prod_{p\in\mathcal S}\epsilon_p(U)
 =(-1)^{\binom h2}
  \left(\frac{\ell_0}{W_{\mathcal S}}\right)
  \prod_j\left(\frac{\ell_0\ell_j\,\operatorname{disc}Q_j}{M_j}\right).
 \quad}
\]
Multiply by the existing ratio
\(\prod_j(\ell_j Q_j(1)/M_j)\) to get the exact second
product. The extra one integer Jacobi symbol is trivial
on the earlier even-valuation locus.

To prove the correction, use the exact local formula of #844.
At \(p\), set \(x_i(p)=d_i(p)\bmod2\), where the depths are
ordered decreasingly, and \(r_p=\sum_i x_i(p)\) as an integer.
There are two distinct cross-prime angular unit contributions.
The prefix ratios \(a_0/a_j\), weighted by the depth gaps,
give the off-diagonal exponent \(x(p)\cdot x(p')\), as in #844.
The additional full angular unit to exponent \(r_p\) gives
base factor \((\ell_0/W_{\mathcal S})\), and off-diagonal
exponent \(r_pr_{p'}\) modulo two. Indeed the valuations of
\(W_{\mathcal S}\) have precisely these parities. The two
off-diagonal kernels together are symmetric. Pairing the
two ordered contributions by quadratic reciprocity yields
exponent
\[
 \sum_{p<p'}\delta_p\delta_{p'}
       \bigl(x(p)\cdot x(p')+r_pr_{p'}\bigr),
 \qquad \delta_p=(-1/p)\text{ as a bit}.
\]
The polarization of \(q(x)=\sum_{i<j}x_i x_j\) on
**arbitrary** binary vectors is exactly that kernel.
Adding the ordinary local Hasse prefactors therefore leaves
\(q(\sum_p\delta_p x(p))=\binom h2\bmod2\). The Frobenius
discriminant and the odd-prefix products are the other Jacobi
factors already accounted for in #844. The only reciprocity
over rational primes in this step is the classical quadratic
reciprocity law, as in [Serre, *A Course in Arithmetic*,
Chapter III](https://link.springer.com/book/10.1007/978-1-4684-9884-4).

This is not a way to make an odd valuation compatible with
local squares; it is an exact sign audit even at such primes,
and explains why the even-valuation formula differs by
exactly one base character.

## One residual angular congruence

For the complete tame collision support, let \(B\) be any
positive odd carrier with exactly that prime support, for
example \(\gcd(W,K_1)\) with degree-prime and 2 parts removed.
Let \(W_c\) be the saturated full part in \(W\).
If \(W_c\) is not an integer square, at least one collision
valuation is odd, rejecting simultaneous local squareness.
Otherwise put \(u=W/W_c\). Now \(\gcd(u,B)=1\), and at each
collision prime \(W\) and \(u\) have the same squareclass
because \(W_c\) is an integer square. Consequently
\[
  \boxed{\quad
    W\in\mathbf Q_p^{\times2}\text{ for every }p\mid B
       \ \Longleftrightarrow\
        \text{there is }x\in\mathbf Z\text{ with }x^2\equiv u\pmod B .
    \quad}
\]
The forward direction uses Hensel lifting for units at
odd primes and CRT. The reverse direction only needs
reduction modulo \(p\) followed by the same unit-square
criterion. The entire tame part of the user's simultaneous
scenario is therefore the square test for \(W_c\), one
modular-square existence condition, and the now explicit
Jacobi sign products. Ramified colliders must separately
be included, with [#837](https://github.com/porarrirr/yamamura-conjecture/pull/837)
for their signs and the ramified radical test for their support.
The modular root can be supplied as a certificate without
factoring the modulus. This equivalence is **not** an efficient
general algorithm for deciding quadratic residuosity in a
composite ring, nor does it imply that a positive Jacobi
symbol supplies such a root.

In the special case that a carrier \(B\) with **odd valuation
at each supported prime** is available, one may replace the
congruence by an exact rational norm equation. Since \(W\)
is odd and positive for the actual harmonic degree, \(u>0\)
is odd. Choose an auxiliary prime \(r\) outside \(2nuB\) in
the reduced class \(r\equiv B^{-1}\bmod 8u\) (Dirichlet).
Then
\[
          X^2-uY^2=BrZ^2
\]
has a nonzero rational point if and only if every collision
angular unit is square. Indeed at \(p\mid B\), the Hilbert
symbol \((u,Br)_p\) is exactly the local angular character
because \(v_p(B)\) is odd. At primes dividing \(u\) and at 2
the second argument is a square unit, and it is positive
at infinity. At other primes than \(r\) both arguments are
units. The extra symbol at \(r\) is forced to be trivial
by the product formula if all the collision symbols are
trivial; conversely any single negative collision symbol
obstructs a rational norm. Hasse–Minkowski completes the
equivalence. Arbitrary even exponents in a carrier cannot
be silently used for this conic reduction; the congruence
version does not have that restriction.

## Why matching signs and a positive angular Jacobi are not enough

The replay gives two exact **synthetic** integral controls on the
split roots \(2,3,4,7\) (the full \((1-X)\)-norm is \(36\)).
At the selected primes 11 and 31, the same two roots are
depth one and the others are units. Prescribe the finitely
many values by integer polynomial CRT. In the first model
both angular units are square; in the second they are
nonsquare at both primes. The actual aggregate Hasse pair
over the selected support is \((-1,+1)\) in **both** models,
and the Jacobi \((u/(11\cdot31))\) is positive in both.
Flipping the contact unit at both primes flips both individual
Hasse signs at each prime but cancels in their products.
These are not harmonic inputs and do not assert either
outcome for an actual complete collision support. They
demonstrate exactly which extra condition the aggregate
signs do not certify.

This gives a limitation for **all** Jacobi moduli built solely
from the depth divisors using products, gcd, lcm, exact
quotients and exact integer roots. In these controls the two
primewise Smith depth vectors are identical. Equal valuations
at the two primes are preserved by each listed operation
(including division by a common exponent when taking a root).
Thus any such modulus supported on the pair weights its two
Legendre characters equally. Flipping both cannot be detected by
any number of these Jacobi tests, not merely the unweighted
one in the example. This limitation does not include congruence
certificates or extra moduli obtained from other directional
coefficients with genuinely differing primewise valuations.

The unconditional formula is also replayed on actual degree
25 at the specified primes 11, 31 and 4572551 of valuation
\(1,2,1\), and on an independent synthetic pair of odd
rational valuations. In addition the checker exhibits small
exact CRT and Dirichlet-class conic data where two negatives
leave the auxiliary prime's symbol positive, even though
both collision symbols are nontrivial.

## Replay and next question

Run `python3 Yamamura/Research/check_aggregate_collision_angular.py`
with Python-FLINT and the pinned [#844 helper](https://github.com/porarrirr/yamamura-conjecture/blob/def0cbe94fab77dae6c8d4616eccb8c4067d9a2e/Yamamura/Research/check_directional_newton_hasse_jets.py)
on `PYTHONPATH`. Lean checks the polarization and finite
characters; the factorization-free local/global reductions
use the written number-field arguments. The next unresolved
step is actual harmonic arithmetic forcing failure of either
the sign bundle or the modular-square condition at every
prescribed degree. The fixed target, result, proof graph and
verifier are untouched.
