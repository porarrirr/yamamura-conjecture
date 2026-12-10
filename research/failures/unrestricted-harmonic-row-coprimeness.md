# Short harmonic rows can have genuine common roots above the quadratic cutoff

Refs #1, #554 and [Bertrand row resultants](../strategies/bertrand-harmonic-row-resultants.md).

The auxiliary assertion that the grouped leading harmonic rows have no common root for *all* \(p>b\) and odd \(t>1\), without requiring \(b\le t^2\) or controlling the order of the root, is false:
- \(b=10,t=3,p=11\): their gcd over \(\mathbb F_{11}\) is \(Y-1\).
- \(b=154,t=3,p=179\): their gcd is \(Y-103\), and \(103\) has order \(178\).

The first fails the relative-irreducibility requirement, because a nontrivial extension cannot have \(X^t-1\) as its minimal binomial. The second fails the odd-order condition for \(x^t\). Neither is a counterexample to Yamamura or to the bounded \(b\le t^2\) result in #554. In the first case all three pair resultants really vanish modulo 11; it is not a finite-precision artifact.

## Why the identity exception at \(b=p-1,t=3\) occurs

For an odd prime \(p>3\), \(X^3-1\) divides the finite logarithm \(H_{p-1}(X)\) over \(\mathbb F_p\) if and only if \(3^{p-1}\equiv1\pmod{p^2}\). This explains the first control and distinguishes identity roots from admissible nonsplit roots.

Indeed the binomial identity modulo \(p^2\) gives
\[
 pH_{p-1}(Z)\equiv 1-Z^p-(1-Z)^p\pmod{p^2}.
\]
Here the harmonic coefficients are interpreted with unit denominators. Work in \(\mathbb Z[Z]/(Z^2+Z+1)\), writing \(z\) for the class of \(Z\). Since \((1-z)^2=-3z\), with \(h=(p-1)/2\) we have \((1-z)^p=(1-z)z^h(-3)^h\). If \(p\equiv1\bmod3\), \(1-z^p=(1-z)z^h\); if \(p\equiv2\bmod3\), \(1-z^p=-(1-z)z^h\), using \(1+z=-z^2\). Denote the sign by \(\epsilon\). The factor \((1-z)z^h\) is a unit at \(p\) (its norm is 3). Thus \(\epsilon-(-3)^h\equiv0\bmod p\), and vanishing of the finite logarithm at the primitive cubic factor modulo \(p\) is equivalent to this congruence holding modulo \(p^2\). The other factor of \(((-3)^h)^2-1\) is a unit at \(p\), so this is equivalent to \(3^{p-1}\equiv1\bmod p^2\). Finally \(H_{p-1}(1)=0\bmod p\) by pairing \(j\) and \(p-j\), and the two factors of \(X^3-1\) are coprime.

Replay: the checker in the linked strategy independently divides the original band polynomials modulo the proposed binomials, checks the exact common gcds, and tests the identity criterion at all 166 primes \(3<p\le1000\). Only \(11\) hits in that scope. This is an explanation of a failed unrestricted auxiliary claim, not an asserted supply of Wieferich primes.
