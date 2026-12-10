# Conjugate-pair positivity and primitive Mersenne detector signs

Refs #1, #124, #302, #539, #541 and #542. The existing published aggregate
positivity and the Mersenne prime-order construction are not new. Here the
positivity applies to **any** integer polynomial and each cyclotomic conductor
greater than two, so it survives deleting a set of conductors. The formal
band-two application uses this instead of assuming that −1 is a square.

## Sign of the primitive part

Write \(C_D=\Phi_D(2)\), where \(D>1\) is odd, and let
\(C_D^*=\prod_{\operatorname{ord}_p(2)=D}p^{v_p(C_D)}\).
Every prime dividing \(C_D\) is odd and is not 3. Let \(P\) be the largest
prime factor of \(D\), and put \(\epsilon=1\) if
\(D=P^a\operatorname{ord}_P(2)\) for some \(a\ge1\), and 0 otherwise.
Then the exact parity is
\[
 C_D^*=C_D/P^\epsilon,\qquad
 \left(\frac{3}{C_D^*}\right)
   =(-1)^{[D\text{ squarefree}]}\left(\frac{3}{P}\right)^\epsilon .
\]

**Proof.** For an odd \(p\) let \(h=\operatorname{ord}_p(2)\). If \(h\nmid D\),
\(p\nmid C_D\). Otherwise set \(t=D/h\). By Möbius inversion on the
cyclotomic product, and lifting the exponent at \(p\),
\[
 v_p(C_D)=\sum_{u\mid t}\mu(t/u)
 \big(v_p(2^h-1)+v_p(u)\big).
\]
For \(t=1\) this is the primitive valuation. For \(t>1\) the constant cancels;
using \(v_p(u)=\sum_{j\ge1}[p^j\mid u]\), the inner divisor sum contributes
only when \(t=p^j\), and then contributes 1. In that case \(h\mid p-1\)
makes \(p\) the largest prime factor of \(D\). This proves the quotient
formula, including the uniqueness of a possible imprimitive factor.

For each odd divisor \(e>1\) of \(D\), \(2^e-1\equiv7\pmod{12}\), so
\((3/(2^e-1))=-1\); the value for \(e=1\) is +1. By multiplicativity and
the cyclotomic Möbius product, \((3/C_D)=(-1)^{-\mu(D)}\), because
\(\sum_{e\mid D}\mu(D/e)=0\). Removing \(P\) once if needed gives the formula.

Thus whenever the displayed sign is −1, there exists a prime \(p\) with
**exact** order \(D\) and \((3/p)=-1\), occurring to odd valuation in
\(C_D^*\). This applies to every squarefree odd \(D>1\) with
\((3/P)=+1\), and also when the imprimitive factor is absent. For example,
every nontrivial divisor of an odd squarefree integer whose prime factors
are all ±1 modulo 12 supplies a different exact-order prime. The sign +1
does not exclude an even number of negative prime valuations. It does
exclude a uniform argument based solely on this sign: for \(D=21\) one has
\(C_{21}=7\cdot337\), with only 337 of exact order 21 and \((3/337)=+1\).

## Application to the fixed discriminant

An odd order makes 2 a square modulo \(p\), so \((2/3\,/p)=-1\) whenever
\((3/p)=-1\). If \(D\mid s\) and \(2p^e\le s^2<3p^e\) for \(e\ge1\),
then \(D\mid\operatorname{ordCompl}_p(s)\), since \(D\mid p-1\).
The normalized geometric-sum residue of #542 is exactly \(2/3\), giving
an actual odd-valuation rational prime distinct from \(p\). The
positivity, conditional residue-to-discriminant implication, six finite
rows and concrete anchors are formalization targets in the accompanying
Lean modules. The general primitive-part Jacobi calculation above is in
prose, not a kernel-checked claim.

The new rows are (probe, order): (7,3), (31,5), (127,7), (79,39),
(103,51), (151,15). For the last three, \(s=117,15683673,225\) respectively
gives a strict-Q3 anchor not covered by #542's 15-row bank. This is not a
claim that these individual degrees were previously unresolved.

Replay: `python3 Yamamura/Research/check_primitive_mersenne_probes.py`.
Within odd \(s\le 2^{32}-1\), the 21-row bank certifies 157,778,065 of
508,757,495 strict-Q3 degrees, up from 141,195,878. The three composite
orders add 1,333,948 over the union with the three new prime-order rows.
These counts are finite integer calculations and separate from Lean.

**Remaining obligation:** even many different exact-order prime options
do not force one to lie in a suitable band for a prescribed \(s^2\).
Do not mistake order availability or the finite union count for pointwise
coverage, and do not infer the numerical size of the odd-valuation prime
from the size of the probe.

## Failure of a universal exact-order selector, and a fallback

At \(s=1279\), a prime, \(n=1,635,841\) is strictly in Q3. The
[Lucas–Lehmer test](https://www.mersenne.org/various/math.php)
gives zero after 1277 iterations, verifying that \(2^{1279}-1\) is prime.
A Mersenne detector in the specialization must have \(D\mid1279\), and
\(D=1\) cannot satisfy \(2^D=1\bmod p\). For \(D=1279\) the unique possible
prime is \(2^{1279}-1>n/2\). It cannot satisfy the band condition for any
\(e\ge1\). This is a counterexample to a universal *Mersenne selector*,
not to the conjecture or to general band two.
In fact the general criterion works at \(p=89,e=3\), with geometric-sum
residue 82 after reducing the exponent modulo 88. Lean checks that
the actual discriminant is nonsquare at that degree using this fallback;
the Mersenne primality replay itself is separately in Python.

## Lean verification status

Both modules compile under Lean 4.36 and are kernel-checked: `Yamamura.Research.OddCyclotomicPositivity` (conjugate-pairing gives nonnegativity of every integer cyclotomic resultant with conductor `> 2`, signed projection nonnegativity at odd degrees, and the signed nonsquare transfer) and `Yamamura.Research.BandTwoPositiveProbes` (six exact Mersenne-order detector rows including composite orders `15, 39, 51`, each successful row forcing an actual odd-valuation prime distinct from the detector). Registered as graph nodes `odd-cyclotomic-positivity-input` and `band-two-positive-probes-input`. The general primitive-part Jacobi parity and degree-universal selection remain unformalized.
