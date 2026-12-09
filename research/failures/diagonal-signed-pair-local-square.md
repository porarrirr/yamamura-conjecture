# Actual diagonal signed pair with square total angular unit

Refs #1, #181 (unsigned pairs), #465/#466 (signed cuts), #467/#468/#469,
and [the squarefree-conductor cut](../strategies/squarefree-conductor-diagonal-dyadic-cut.md).
The refuted auxiliary implication is that every above-degree column
having two odd places and negative sign for a ratio with nonzero
dyadic contrast must give a local nonsquare after including the
remaining angular unit. This example uses a composite-conductor
diagonal cubic field and a partially split above-degree prime.
It does not decide the corresponding narrower implication for
prime-conductor fields or fully split primes.

## The signed pair is actual

Take \(n=7137^2=50936769=3^4 13^2 61^2\), \(k=n/3=16978923\),
and \(p=n+k+1=67915693\) prime. This degree is in Q3 at \(2^{25}\).
The cubic diagonal quotient of conductor \(793=13\cdot61\) is
\([a]_{13}+2[a]_{61}\), using generator 2 in each local cubic quotient.
Both labels of 2 are 1, so 2 splits in the resulting cubic field;
the class of 3 is 1. With
\(\gamma=-9\eta_1-7\eta_X-8\eta_{X^2}\), the exact period norm is
of absolute value \(512\) and its only dyadic support is one place
with odd valuation. In the order of conjugate gamma supports the
dyadic vector is \((0,1,1)\), yielding ratio contrasts \((1,0,1)\).

The only two zero residues among the split critical roots are
\(41678604,30971853\). Both have order \(k\) and normalized depths one
with digits \(43337472,23607830\). The labels in the diagonal cubic field
are 0 and 1. For the three conjugate ratios their Euler signs are
\((+,-,-)\) and \((-,-,+)\), giving a negative column for ratios
0 and 2, each having dyadic contrast 1. These are actual
values of the constant-1 harmonic polynomial, not shifted controls.

## The total local squareclass

The split nonzero complement is \(54541366\).
Including the two stationary digits gives the split unit \(33108548\).
For the nonsplit roots, write \(F_n(X)=A(X^3)+XB(X^3)+X^2C(X^3)\).
By the relative formula in #469, the nonsplit complement is the
product of \(A^3+B^3Y+C^3Y^2-3ABCY\) over
\(Y^k=1,\ Y^{k/3}\ne1\). Exact modular Fourier evaluation
gives \(54164646\ne0\), so there are **no other zero critical values**.
This value is itself a square: \(20997877^2\bmod p\).
The valuation of the actual resultant is thus exactly two and
its total normalized unit is
\[
  33108548\cdot54164646\equiv62895789\equiv33669152^2\pmod p.
\]
Since \(n\) is square, this gives local **square** discriminant at
the identified above-degree signed column. It contradicts universal
angular rescue for these diagonal signed columns, not the conjecture.

In fact the same degree has a simple nonsquare witness at **11**.
Here \(2\cdot11^7\le n<3\cdot11^7\) and \(11\nmid n\).
Normalize the derivative-root products by \(11^7\). The leading
logarithmic band is a monomial times \(1+X/2\), with the power
\(11^7\) permuting the critical roots. The monomial product is 1,
and the band product over the nonidentity \(n\)-th roots is
\((2^n+1)/(3\cdot2^{n-1})\equiv2\bmod11\), a nonsquare.
The removed power \(7(n-1)\) is even. Thus this is not an actual
counterexample to the global Yamamura claim.

## Exact replay and next goal

- g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/check_diagonal_angular_split.cpp -o /tmp/q3diag-angular-split && /tmp/q3diag-angular-split
- python3 Yamamura/Research/check_diagonal_angular_relative.py --large (python-flint)
- python3 Yamamura/Research/check_diagonal_cubic_dyadic.py (python-flint, SymPy)
- python3 scripts/verify.py

The C++ calculation scans all \(k-1\) split critical residues by
the reflected carry recurrence. The Python calculation recovers the
period multiplication table and the dyadic/odd signs, uses inverse
Newton lifting and Horner for the two angular digits, and obtains the
remaining product by exact cyclic convolution modulo \(p\), not
floating-point FFT. For a primitive \(k\)-th root \(w\), the
standard chirp identity
\(w^{ij}=w^{i^2/2} w^{j^2/2} w^{-(i-j)^2/2}\), indices modulo odd \(k\),
shows why the linear convolution folded modulo \(X^k-1\)
evaluates all three rows exactly. The check takes a few minutes and
uses substantial memory. The numerical bridge is not a Lean
discriminant endpoint; Lean checks the finite coefficient lemmas,
residual arithmetic and explicit square root.

The remaining problem is pointwise choice of a different prime
or an independent global nonsquareness argument. Having a
signed odd ideal support does not by itself force a local
quadratic witness, even after the whole angular unit is included.
