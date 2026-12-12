# Coordinate-wise Band-2 erasures and the exact residue-only limitation

Refs #1, #602, #614, #638 and #640. This is a separate refinement of the two-packet method, not a new pointwise proof for an unbounded range. It uses the [published resultant reduction](https://math.colgate.edu/~integers/z39/z39.pdf), §1.

## Primitive lower/upper residues without division by zero

Let \(s>1\) be odd, \(n=s^2\), \(S_m=(X^m-1)/(X-1)\), \(G=L_n F_n\), and set
\[
 A=\operatorname{Res}(S_s,G),\qquad
 B=\operatorname{Res}(T,G),\quad T=\sum_{j=0}^{s-1}X^{sj}.
\]
Thus \(AB=\operatorname{Res}(S_n,G)\) and represents the rational discriminant class: the factor \(n/L_n^{n-1}\) is a rational square and \(\binom n2\) is even. Both \(A,B\) are odd because \(G\) reduces to a monomial with odd coefficient modulo \(2\), and both monic packet polynomials have constant term 1. Thus they are nonzero and positive by complex conjugate pairing.

Take an odd prime \(p\) and \(P=p^e\) with \(e\ge1,\ 2P\le n<3P\). Write \(u=L_n/P\bmod p\), a nonzero element. The only indices of maximal \(p\)-valuation in the coefficient list are \(P,2P\), so \(G\bmod p=u(X+X^2/2)^P\). For either packet polynomial \(H=S_s,T\), of even degree \(d\) and constant term 1, multiplicativity of the resultant gives
\[
 \operatorname{Res}(H,G)\equiv u^d2^{-d}H(-2)\pmod p.
\]
This is true even when reduction is inseparable. The scaling factors are all nonzero squares. In particular, for \(p>3\) and \(x=(-2)^s\bmod p\), the two sign/zero representatives are
\[
 a=(1-x)/3,\qquad b=\begin{cases}
 (1-x^s)/(1-x),&x\ne1,\\
 s,&x=1.
 \end{cases}
\]
At a singular probe, at least one packet retains its sign unless \(p\mid s\) and \(x=1\). If \(x\ne1\) and \(x^s=1\), the lower packet is a unit, even though the upper packet vanishes. If \(x=1\) and \(p\nmid s\), the lower packet vanishes and the upper has the sign of \(s\). The exception cannot be dropped: \(s=55,\ p=11,\ P=1331\) gives two zeros in the actual resultants.

## Optimality for exact modulo-\(p\) data

Fix a finite set \(E\) of nuisance primes and a disjoint finite set \(P_0\) of odd probe primes. An observed pair \((a_p,b_p)\) may be **exact residues of the actual packets**, not just signs. For \(C=A,B,\) or \(AB\), keep the ordinary Legendre sign at each probe where \(C\) is a unit. A sign bit takes value 1 for a nonsquare. Then the following are equivalent:

1. The residue observations force \(C\) to have some odd valuation outside \(E\) for *every* pair of positive odd integer realizations of those residues.
2. No squarefree product \(u\) of the odd primes in \(E\) matches all the retained signs for \(C\).

Necessity of sign matching for \(C=u z^2\) is immediate. Here is the converse construction, showing no extra information is hiding in the erased coordinates or exact unit residues. For \(C=A\), let \(A=u z^2\): at a probe with \(a_p=0\) prescribe \(z=0\bmod p\); otherwise solve \(z^2=a_p/u\bmod p\) using the compatible sign. Simultaneously prescribe \(z\) odd, then choose a positive \(z\) by CRT. Choose \(B\) independently by CRT with its stated residues and positivity/oddness; the case \(C=B\) swaps the roles. For \(C=AB\), choose \(A=r z^2,\ B=u r w^2\), where \(r\) is a positive odd integer coprime to all probes. Locally choose the sign of \(r\) to match the sign of \(a_p\) if nonzero, otherwise the sign of \(b_p/u\) if nonzero, otherwise freely. If both residues are nonzero, consistency is exactly the assumed sign of \(a_pb_p/u\). Choose any nonzero representative with each specified sign and patch \(r\) by CRT. Then prescribe square roots \(z,w\) of the required local quotients, using zero where needed, and patch them as above. This gives \(AB=u(rzw)^2\) and even valuations at erased probe coordinates in the constrained packet model.

Consequently, solve three separate binary linear systems on the nuisance prime exponents. A single singular row may now constrain \(A\) or \(B\); it contributes no new equation for \(AB\). Inconsistency for all three means that the parity vectors of \(A,B\) modulo the nuisance support are independent. Whole-row erasure is strictly weaker for that purpose. **For \(AB\) alone**, however, improving the unit-residue formula or mixing different packet coordinates cannot beat the regular \(AB\) equations without further facts about the actual resultants; the countermodels can even match the exact zeros and exact units. The countermodels are arbitrary integers, not presumed actual harmonic resultants. Additional local digits, cross-probe arithmetic on the actual packets, or new regular probes are not subject to this exclusion.

## Reproducible strict-Q3 controls

With nuisance support \(\{3,5,7\}\), in each of these two panels the four regular probes imply \(AB\) has odd support outside the nuisance set, but not independence. The last probe restores independence.

| root \(s\) | degree | regular probes | singular probe | retained packet |
|---:|---:|---|---:|---|
| 83 | 6889 | 2297, 2309, 2311, 2383 | 2657 | \(B\) |
| 165 | 27225 | 23, 101, 107, 9091 | 10891 | \(A\) |

For \(s=83\), the nuisance character row at \(2657\) equals the row at \(2297\), yet \(B\) has opposite signs. For \(s=165\), the same occurs for \(A\) at \(10891\) and \(9091\). Replay:
\[
\texttt{python3 Yamamura/Research/check\_band2\_partial\_erasure.py}.
\]
The replay computes 11 dense FLINT resultants from the original integer-source polynomial and both packet divisors, including the double-zero control, and exhaustively tests exact product-class CRT models over micro-panels at \(3,5,7\). The Lean module checks the complete local Boolean compatibility table and both rescued coordinate contradictions; the resultant and CRT linkage is the written proof above. Run the ordinary verifier separately. No full conjecture or eventual pointwise selector is asserted. Next obligation: extract genuinely new constraints from the first nonzero angular digit at erased coordinates, or produce a regular probe for every given root.



Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.BandTwoPartialErasure` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.BandTwoPartialErasure` compiles under Lean 4.36 and is kernel-checked: coordinate-erasure compatibility for product/first/second signs and the exact s=83/s=165 nuisance-row consistency and incompatibility certificates. Registered as graph node `band2-partial-packet-erasure-input`. The residue-only limit argument beyond these finite rows remains unformalized.
