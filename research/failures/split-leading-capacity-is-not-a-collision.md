# A below-degree split candidate can pass the old tests but have no active orbit

Refs #1, #556, and [the joint norm-one check](../strategies/split-norm-one-band-capacity.md).

The auxiliary implication from the **arithmetic capacity and relative-splitting conditions alone** to the existence of an actual harmonic collision is false. This was not needed in #556; it shows why a scan of its survivor congruences is not a scan of actual collisions.

With \(q=1291\), \(n=q^2=1666681\) in strict Q3, and \(p=135119\), the leading exponent is \(e=1\), digit \(b=12\), and \(f=\operatorname{ord}_q(p)=5\). One has \(p^5\equiv1\bmod q^2\) and \(2f=10\le b-1=11\); the two possible conductor degrees fit the old budget. Both probes have exact primality checks by trial division. But modulo \(p\), the actual leading polynomial \(P_{12}=12\sum_{j=0}^{11}X^j/(j+1)\) is coprime to both \(X^q-1\) and \(X^{q^2}-1\). No nonidentity conductor orbit is active. The compound cut independently removes this prime.

Replay: the first printed control of the linked Python checker uses modular powering and polynomial gcd; no coefficients of \(F_n\) are truncated except by the proved leading-band identity. This is not a statement about the full local discriminant unit or a counterexample to the conjecture.
