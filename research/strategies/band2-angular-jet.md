# A single angular jet decides the tame singular Band-2 squareclass

Refs #1, #602 and #641. The [published discriminant reduction](https://math.colgate.edu/~integers/z39/z39.pdf), §1, gives the resultant used here. This note resolves the complementary unit in the singular tame Band-2 case, gives explicit even-valuation witnesses and exact local squares, and bounds how many high-precision prefixes remain unresolved. It does not prove the conjecture at arbitrary degrees.

## Whole discriminant, not just the vanishing factor

Let \(n=s^2>1\) with \(s\) odd, \(p\ge5\) prime, \(p\nmid s\), \(P=p^e\) with \(e\ge1,\ 2P\le n<3P\), and \((-2)^n=1\bmod p\). Write \(G=P F_n\) and \(S_n=(X^n-1)/(X-1)\). The reduction
\[
 \bar G=(X(X+2)/2)^P
\]
has precisely one common root with \(\bar S_n\), namely \(-2\), since \(\bar S_n\) is squarefree and \(\bar S_n(0)=1\). Let \(\zeta\in\mathbb Z_p^\times\) be the Teichmüller lift of \(-2\). It is the unique lifted root of \(S_n\) in this residue class. Put \(g=G(\zeta)\) and \(C=\operatorname{Res}(S_n/(X-\zeta),G)\).

The complementary resultant is a unit with explicit residue. Over the residue algebraic closure,
\(\prod_{\beta\ne-2}\beta=-1/2\) for the other roots of \(S_n\), since all the roots have product 1. Also \(\prod_{\beta\ne-2}(\beta+2)=-S_n'(-2)\) since \(n-2\) is odd, and
\[
 S_n'(-2) = n(-2)^{n-1}/(-3)=n/6.
\]
It follows that \(\bar C=n/(6\cdot 2^{n-1})\). Raising an element of the base field to \(P\) does not affect this reduction. The rational discriminant is \(nP^{-(n-1)}gC\), because \(\binom n2\) is even; the prefactor is a square. Since \(n=s^2\), \(C/6\) is a unit with square reduction. Hence
\[
 [\operatorname{disc}(F_n)]=[6g]\quad\text{in }\mathbb Q_p^\times/\mathbb Q_p^{\times 2}.
\]
In particular, if \(g=p^v w\) with \(w\) a unit, the local discriminant is square exactly when \(v\) is even and \(6w\bmod p\) is square. Its actual valuation is \(v-e(n-1)\). Nonvanishing of the discriminant follows from the literature's irreducibility; existence of a nonzero higher \(p\)-adic digit is not an extra pointwise hypothesis.

## First digit and uniform digit-tree pruning

Let \(r=\lfloor n/p^{e-1}\rfloor-2p\), \(x=-2\bmod p\), \(h_j(x)=\sum_{i=1}^j x^i/i\bmod p\), and \(q_p(a)=(a^{p-1}-1)/p\bmod p\). Modulo \(p^2\), \(\zeta=(-2)^p\), and
\[
 g/p\equiv \mathbf1_{e=1}+3q_p(3)+4h_r(x)\pmod p.
\]
Indeed, the contributions of maximal-denominator indices \(P,2P\) give \(2q_p(2)\) in that digit, from \(\zeta+\zeta^2/2\); the two complete lower-denominator blocks carry coefficient \(1+x=-1\), not \(1+x+x^2\), and the last tail carries \(x^2=4\). The finite-log binomial identity \(h_{p-1}(-2)=(1+2^p-3^p)/p\bmod p=2q_p(2)-3q_p(3)\) cancels the base-2 term. The constant term contributes only for \(e=1\).

More generally, for \(k\ge1,\ e\ge k\) the normalized value modulo \(p^k\) depends only on \(D_k=\lfloor n/p^{e-k+1}\rfloor\), independently of \(e\). Denominators with \(p\)-valuation below \(e-k+1\) vanish; writing the other indices as \(j p^{e-k+1}\) uses \(\zeta^{p^a}=\zeta\), and the constant vanishes at that precision. Each prefix has \(p\) children \(D_{k+1}=pD_k+r\), \(0\le r<p\). When \(e\ge k+1\), the value modulo \(p^{k+1}\) at child \(r\) differs from child \(0\) by exactly
\[
 p^k x^{D_k} h_r(x)\pmod{p^{k+1}}.
\]
Only the new denominator stratum changes, and \(x^{pD_k+i}=x^{D_k+i}\). Thus whenever the parent vanishes at precision \(k\), at most the largest fibre size of \(h_r(x)\) children vanish at precision \(k+1\). This is exact for every controlled prefix, not an independence or random-digit approximation.

For \(p=11\) the weighted prefix list is \([0,9,0,1,5,3,10,9,8,0,10]\), with maximum fibre size 3. Among the 121 depth-stable prefixes at precision 3, there are 88 with odd valuation, 17 with valuation 2 and nonsquare angular unit, 13 with valuation 2 and square angular unit, and three unresolved. These counts refer to prefix cells under the tame singular hypothesis, not the density of all strict-Q3 roots. Precision 4 leaves only 2909 and 2931. Precision 5 leaves only 32242 and 32248. At each fixed \(k\ge5\), among all \(11^{k-1}\) depth-stable leading prefixes, at most \(2\cdot3^{k-5}\) lack a decision at precision \(k\). This decay does not bound the precision uniformly for each root.

## Infinite strict-Q3 families, including genuine local failure

At \(s=675\) the third prefix is 342, \(g\bmod 11^3=605=5\cdot11^2\), hence \(6w\) is nonsquare. At \(s=1895\) the third prefix is 245, \(g\bmod 11^3=847=7\cdot11^2\), hence the discriminant is square in \(\mathbb Q_{11}\). Both are strict-Q3, tame, and singular. Multiplying either root by \(11^a\) would lose tameness, so instead take \(s_a=s\,11^a+10\), \(a\ge1\). The roots stay odd, \(5\mid s_a\), \(11\nmid s_a\), and \(-2\) has order 5 at 11. The ratio \(s_a^2/11^{2a}\to s^2\) from above preserves its third prefix for all sufficiently large \(a\); the seed points lie strictly inside their cells. The powers \(11^{2a}\) have recurrent dyadic phase, since \(\log_2 11\) is irrational. An infinite subsequence therefore returns to the same strict dyadic quartile. Exact transported examples are \(81685^2=6672439225\) for the nonsquare class and \(20855^2=434931025\) for the square class. The first family has even valuation and would be missed by a parity-only test; the second shows singularity does not suffice. These are composite-root families, not a result on arbitrary prime squares.

## Replay and next obligation

Run the Python checker with FLINT and SymPy. It compares the first-digit identity against independent valuation-stratum sums, replays the prefix tree, and checks actual roots by independent Hensel lifting and dense Horner evaluation. At the two #641 anchors it separately computes the complementary resultant over the residue field via FLINT. The Lean module checks the exact 11-prefix fibre bound and third-precision counts, the anchor arithmetic and signs; the resultant linkage and the digit-tree argument are written proofs. Keep the fixed target and proof graph unchanged.

Next obligation: use tame singularity at a degree-adapted prime with a specific surviving angular digit, or combine with regular probes. At \(p=11\) this singular branch requires \(5\mid s\), so it cannot settle arbitrary prescribed prime-square roots.



Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.BandTwoAngularJet` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.BandTwoAngularJet` compiles under Lean 4.36 and is kernel-checked: the mod-11 finite-log prefix table and fibre bound, the stable-depth third-digit classification over all 121 residue classes (3 vanished / 88 split / 13 and 17 angular classes), anchor digits and third-quartile windows. Registered as graph node `band2-angular-jet-input`. The digit-tree pruning of the full singular Band-2 angular squareclass remains unformalized.
