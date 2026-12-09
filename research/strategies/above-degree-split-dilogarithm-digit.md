# Recover the split-prime angular digit by root-of-unity averaging

Refs #1, #21 (small-prime finite-log second digit), #181 (split angular-unit
counterexamples without cubic labels), #344/#440 (other dilogarithm digits),
#462/#465, and the [actual signed pair](../failures/above-degree-signed-cubic-pair.md).
This is a paper identity for the actual coefficients, not a witness-existence
theorem. The main purpose is to expose the arithmetic absent from the
signed-parity obstruction.

For \(p\ge5\) prime and \(p-1=mn\) with \(m>1\), write
\(D_p(t)=\sum_{j=1}^{p-1}t^j/j^2\) over \(\mathbb F_p\).
Let \(y\) be \(p\)-integral, and take the whole group \(\mu_m\) of
Teichmüller roots in \(\mathbb Z_p\). All \(n\)-th roots mod \(p\) are
\(m\)-th powers of residues \(y\). The identity is
\[
 F_n(y^m)\equiv 1-
 \frac{\sum_{\omega\in\mu_m}(1-\omega y)^p-m}{p}
 -p\sum_{\omega\in\mu_m} D_p(1-\omega y)\pmod{p^2}.
\]
The numerator is \(p\)-divisible, and root lifts modulo \(p^3\) suffice.
At a nonidentity singular critical residue the formula gives the
stationary angular digit: the Fermat quotient sum is 1 modulo \(p\),
and subtracting it from 1, then dividing the full formula by \(p\),
gives the normalized actual unit modulo \(p\). If that is zero one
must compute higher digits. The complementary factors are obtained
at the first digit, not discarded.

For a direct proof, let \(L_p(X)=\sum_{j=1}^{p-1}X^j/j\) and
\(S(X)=\sum_{j=1}^{p-1} H_{j-1} X^j/j\), with \(H_0=0\).
Binomial expansion gives
\[
 \frac{1-X^p-(1-X)^p}{p}\equiv L_p(X)-p S(X)\pmod {p^2}.
\]
The left hand side is symmetric in \(X\) and \(1-X\); hence
\(L_p(1-X)=L_p(X)\) modulo \(p\). The coefficient differences of the
harmonic numbers and \(H_{p-1}=0\bmod p\) give
\((1-X)S'(X)=L_p(X)\). Since \(D_p'(X)=L_p(X)/X\) and
\(D_p(1)=0\), comparing derivatives and the constant term, in degrees
strictly less than \(p\), gives \(S(X)=-D_p(1-X)\).
This is the classical Granville congruence, as recorded in
[Mattarei–Tauraso, equation (7)](https://arxiv.org/abs/1012.1308);
the application here is the root-of-unity filter for the Yamamura
critical data. Average by summing the congruence over \(\omega y\).
In the linear logarithm only exponents \(mk\) survive and the factor
\(m\) cancels the denominator factor \(m\); the \(X^p\) term vanishes
for \(m>1\). For \(m=1\), include the term \(y^p\) in the displayed
numerator (so the displayed formula without it is for \(m>1\)).
This proves the formula for every completely split above-degree
prime \(p=mn+1\) with \(m>1\).

The independent Python replay evaluates the actual pair at
\(p=213859=2\cdot106929+1\) by evaluating the two dilogarithm values
and the numerator mod \(p^3\), without that pair's direct \(F_n\)
coefficient evaluation. It also compares general \(m>1\) to direct
harmonic evaluations for small \(p\). The positive angular result for
the actual pair differs from the exactly signed but deliberately
perturbed counterexample. A uniform determination of the sign of the
total normalized unit is still open: the formula alone gives neither
the sign of the dilogarithm-corrected singular units nor a prime
selection theorem.
