# The singular inert third-band angular norm

Refs #1, #165, #215, #230, #601 and #642. This concerns the genuinely vanishing **irreducible quadratic** factor, not the regular inert residues or the single linear Band-2 factor. We use the [published discriminant–resultant identity](https://math.colgate.edu/~integers/z39/z39.pdf), §1.

## Exact complementary squareclass

Let \(n=s^2\) with \(s\) odd, \(p\nmid n\) with \(p\ge5\), \(P=p^e\), \(e\ge1\), and \(3P\le n<4P\). Put
\[
 S_n(X)=\frac{X^n-1}{X-1},\quad
 G=P F_n,\quad H(X)=X^2+\tfrac32 X+3 .
\]
Assume \(H\) is irreducible modulo \(p\), and its roots \(\alpha,\beta=\alpha^p\) satisfy \(\alpha^n=1\). In particular \(p\ne13\) (double root), \(p\ne11\) (root 1). Reduction gives \(G\bmod p=(XH(X)/3)^P\), and precisely \(\alpha,\beta\) are the singular roots of \(S_n\); the latter is separable by \(p\nmid n\). Their Teichmüller lifts form an unramified quadratic pair. Let \(\zeta\) lift \(\alpha\), and \(g=G(\zeta)\).

The product of the nonsingular roots of \(S_n\) is \(1/3\). For \(z\in\{\alpha,\beta\}\), the product of their differences from \(z\) is \(S_n'(z)/H'(z)\): both sign changes are even since \(n-3\) is even. The products at the two marked roots are
\[
 S_n'(\alpha)S_n'(\beta)=\frac{n^2}{3H(1)},\quad
 H'(\alpha)H'(\beta)=39/4,\quad H(1)=11/2 .
\]
Consequently the exact complementary unit residue (with repeated Frobenius acting trivially on the base field) is
\[
 C \equiv 3^{-(n-3)}\frac{8n^2}{3861}\pmod p .
\]
It has squareclass \(858=2\cdot3\cdot11\cdot13\) since the other factors differ by squares. The remaining resultant is \(\operatorname{N}(g)\) from the unramified quadratic field. The rational square prefactor gives
\[
 [\operatorname{disc}(F_n)]=[858\,\operatorname{N}(g)]
      \quad\text{in }\mathbb Q_p^\times/\mathbb Q_p^{\times2}.
\]
If \(g=p^v w\), the full valuation is \(2v-e(n-1)\), always even, and the class is determined by \(\chi_p(858\,\operatorname N(\bar w))\). Nonvanishing follows from the published irreducibility. No first nonzero digit or simplistic norm-square implication is assumed.

### Restriction to composite roots

This singular inert case is impossible at any prime-power degree \(n=q^a\) with \(q\) odd. In the cyclic multiplicative group over \(\mathbb F_{p^2}\), a nontrivial \(q\)-power order divides only one of \(p-1,p+1\), since their gcd is 2. In the former case the root lies in \(\mathbb F_p\); in the latter its norm is \(1\), although its norm is \(3\). More generally the order of \(\alpha\) must have at least two odd prime divisors: its components in \(p-1\) and \(p+1\) are both nontrivial, one for the norm, the other for the nonidentity Frobenius. Thus a successful angular method in this branch cannot by itself settle even a single prime-root family.

## Stable vector digits rather than a scalar exponent

For \(k\le e\) let \(D_k=\lfloor n/p^{e-k+1}\rfloor\). Working modulo \(p^k\), let \(\sigma\) be unramified Frobenius and conjugate \(G(\zeta)\) by \(\sigma^{-e}\), which preserves valuations and norms. Terms with insufficient denominator valuation vanish; for each \(0\le t<k\) the surviving \(p^t\)-weighted stratum is
\[
 p^t\!\!\!\sum_{\substack{1\le j\le\lfloor D_k/p^{k-1-t}\rfloor\\p\nmid j}}
       \frac{(\sigma^{-t}\zeta)^j}{j}.
\]
This is independent of \(e\). Removing the common phase matters: when \(e\) changes parity the untwisted two coordinates switch by conjugation. At child \(pD_k+r\) the change from child 0 at the next precision is the vector
\[
 p^k y^{pD_k} h_r(y)\pmod{p^{k+1}},\qquad
 y=\sigma^{-k}\alpha,\quad h_r(y)=\sum_{j=1}^r y^j/j .
\]
Only the new stratum changes. Note the exponent is \(pD_k\), not \(D_k\), because \(y\) is not in the base field. Thus if a parent vanishes, the maximum fibre size of this vector prefix is a rigorous cap on surviving children. In every inert case increments separated by one or two positions cannot collide by linear independence of \(1,y\); a gap of three requires start \(r=0\): reducing \(1/(r+1)+y/(r+2)+y^2/(r+3)\) gives \(r+3=3(r+1)\) and \(2(r+3)=3(r+2)\). The collision at \(0,3\) really occurs.

## At 179, complete singular tame classification at precision 2

The quadratic is inert and the root order is exactly \(801=9\cdot89\). Therefore for odd squares the singular condition is exactly \(267\mid s\); tameness still requires \(179\nmid s\). The bounded search verifies no good inert odd-order prime below 179, and at 179 no such odd-square Band-3 degree at heights 1 or 2. At height \(e\ge3\) the 179 second-precision cells are all resolved: **86 locally nonsquare, 93 locally square**; the normalized norm valuation is exactly 2 in every cell. The vector partial sum has a single collision, \(h_0=h_3=0\), and maximum fibre 2.

| \(s\) | \(n=s^2\) | \(e\) | second remainder \(r=D_2-3p\) | first unit in basis \(1,\alpha\) | \(858\operatorname{N}(w)\bmod p\) |
|---:|---:|---:|---:|---|---:|
| 56871 | 3234310641 | 4 | 26 | \((48,112)\) | 167, nonsquare |
| 57405 | 3295334025 | 4 | 37 | \((93,10)\) | 100, square |

Both are strict-Q3. For either seed, \(s_a=s\,179^a+534\) stays odd and divisible by 267, and is coprime to 179 for \(a\ge1\). As \(s_a^2/179^{2a}\to s^2\) these seeds preserve the exact leading cell for all sufficiently large \(a\), since both start strictly inside their cells. Recurrence of \(2a\log_2 179\bmod1\) returns both types to the strict dyadic quartile infinitely often. The nonsquare family cannot be certified by a valuation-only test at 179. The square family is a genuine local failure, not a counterexample to the conjecture.

## Evidence and first remaining goal

Replay the exact Python/FLINT checker. It independently lifts the order-801 root by Newton, checks the whole dense degree-96921 branch and the complementary resultant over the residue field, compares all 179 stable vector cells, checks the first higher-child increment, and checks actual strict-Q3 and transported classes. Lean checks the finite ring arithmetic, root powers, fibre size and cell classification; the resultant, Frobenius and norm linkage is the written proof. Target, Result and proof graph are untouched. The main unresolved obligation is a regular or split singular probe for every prescribed prime root, or eventual global control of surviving odd valuations.



Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.InertBandThreeJet` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.InertBandThreeJet` compiles under Lean 4.36 and is kernel-checked: root-pair order certificates at 179 and its squared lift, the stable-cell jet classification over all 179 cells (93 square / 86 nonsquare / none vanished), anchor quartiles and the exact fibre table. Registered as graph node `inert-band3-jet-input`. The full inert Band-3 squareclass resolution remains unformalized.
