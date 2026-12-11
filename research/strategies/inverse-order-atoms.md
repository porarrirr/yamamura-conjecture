# Degree-adaptive inverse-order atoms

Refs [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7590328886), #202, #580 and #584. Target exploration; no graph or endpoint changes.

For an odd square \(n=s^2>1\), let \(M=(n+1)/2\) and \(A_d=\Phi_{2d}(2)\) for \(d\mid M\). For every squarefree divisor \(d>1\) of \(M\), there is a distinct prime \(p\equiv3\pmod8\) of exact order \(d\) for \(-2\bmod p\), with odd valuation in \(A_d\). If \(2p^e\le n<3p^e\) for any \(e\ge1\), this \(p\) detects the **full discriminant** and forces an actual odd-valuation prime outside \(2d\). The size-band condition is essential and fails for some strict-Q3 degrees, as proved in the [failure note](../failures/inverse-order-band-alignment.md).

## 1. Exact parity of all cyclotomic atoms, including composite orders

\(M\) is odd. Every prime \(q\mid M\) satisfies \(s^2\equiv-1\bmod q\), so \(q\equiv1\bmod4\). For odd \(d\), factor \(2^d+1=\prod_{t\mid d}\Phi_{2t}(2)\) and apply multiplicative Möbius inversion:
\[
 A_d=\prod_{t\mid d}(2^t+1)^{\mu(d/t)}\equiv3^{\mu(d)}\pmod8 .
\]
Reduction of fractions is legal in \((\mathbb Z/8)^\times\) because every factor is odd. Each \(t>1\) contributes \(2^t+1\equiv1\bmod8\), and \(t=1\) contributes 3. Hence \(A_d\equiv3\bmod8\) exactly for squarefree \(d\), and \(1\bmod8\) otherwise.

If \(p\mid A_d\), it divides \(2^d+1\), so \(x=-2\) satisfies \(x^d=1\) in \(\mathbb F_p\). Since \(d\) is odd, \(x=(x^{(d+1)/2})^2\). The supplementary law at \(-2\) gives \(p\equiv1\) or \(3\bmod8\). If \(p\equiv3\bmod8\), then \(p\nmid 2d\) because all prime factors of \(d\mid M\) are \(1\bmod4\). In this good characteristic, roots of \(\Phi_{2d}\) are exactly primitive \(2d\)-th roots, by the separable factorization of \(X^{2d}-1\) (also Mathlib's `Polynomial.isRoot_cyclotomic_iff`). Thus 2 has exact order \(2d\); as \((-2)^j=1\) implies \(2^{2j}=1\), it follows that \(-2\) has exact order \(d\).

The sum \(\sum_{p\equiv3\bmod8}v_p(A_d)\) is consequently odd exactly for squarefree \(d\). For each of the \(2^{\omega(M)}-1\) nontrivial squarefree divisors of \(M\) this produces a prime of odd **atom** valuation, distinct across orders. The prime-order construction of #580 is recovered for prime \(d\). The parity at these atoms is not a parity assertion about the discriminant.

## 2. Why alignment certifies the actual discriminant

Put \(S_n(X)=1+X+\cdots+X^{n-1}\) and \(F_n(X)=1+\sum_{k=1}^nX^k/k\). For \(n\equiv1\bmod4\), the derivative identity \(F_n'=S_n\), leading coefficient \(1/n\) and the positive sign give
\(\operatorname{disc}(F_n)=n\operatorname{Res}(S_n,F_n)\).
In Band 2 at \(p\),
\[
 p^eF_n(X)\equiv X^{p^e}+\tfrac12 X^{2p^e}\pmod p,\quad
 \operatorname{Res}(S_n,p^eF_n)\equiv 2^{-(n-1)}S_n(-2)\pmod p .
\]
Frobenius permutes the roots of the prime-field polynomial \(S_n\) with multiplicities, even if \(p\mid n\). The monomial has product 1 because \(S_n(0)=1\) and \(n-1\) is even. The same even degree gives the positive sign in evaluating \(S_n(-2)\). Since \((-2)^{n+1}=1\) and \(p>3\), the geometric sum is \(-(-2)^{-1}=1/2\), a nonzero nonsquare for \(p\equiv3\bmod8\). Both leading-scalar and rational discriminant multipliers are squares, so this witnesses nonsquareness without any cross-conductor condition.

For the claim about actual prime valuations set \(L=\operatorname{lcm}(1,\ldots,n)\) and \(J=\operatorname{Res}(S_n,LF_n)\). This positive integer (conjugate-pair product and nonzero congruence) has discriminant multiplier \(nL^{-(n-1)}\), a square. It is odd since \(LF_n\bmod2\) is a monomial; its Legendre symbol at the detector \(p\) equals that of the scaled resultant. Hence some odd \(q\ne p\) has \(v_q(J)\) odd and \((q/p)=-1\). If \(q\mid d\), then \(q\equiv1\bmod4\) and \(p\equiv1\bmod q\), so reciprocity gives \((q/p)=1\), a contradiction. The forced prime is outside \(2d\); its value or size is not asserted.

| root \(s\) | detector \(p\) | exact order \(d\) | \(p^e\) | normalized resultant mod \(p\) |
|---:|---:|---:|---:|---:|
|57|11|5|1331|2|
|83|2731|13|2731|2|
|1777|1091|545|1190281|2|

All rows satisfy strict Q3. The last example excludes 5 and 109 from the forced odd-valuation prime. The exact replay scans the actual scaled coefficients and evaluates the multiplication determinant on \(\mathbb F_p[X]/(X^n-1)\) by the cycles of the shift. It divides out the \(X-1\) factor; no separability assumption or geometric sum formula is used in that calculation.

## 3. Escaping the inverse-only obstruction: a second, offset-based atom selector

For \(a=-2\) and \(a^{n+j}=1\), \(a\ne1\), there is the exact identity
\[
 a^j S_n(a)=-S_j(a).
\]
If \(a\) is a square at the probe, it suffices that \(-S_j(a)\) be a unit nonsquare. For an odd offset \(j>1\) with \(3\nmid j\), write \(B_j=S_j(-2)=(2^j+1)/3\). This is odd, \(B_j\equiv3\bmod8\), and \(3\nmid B_j\): modulo 9 the numerator is 3 or 6. For \(t\in(\mathbb Z/j)^\times\), define
\[
 \epsilon_j(t)=\left(\frac{(1-(-2)^t)\,3^{-1}\bmod B_j}{B_j}\right)
\]
by the Jacobi symbol, with the inverse taken modulo \(B_j\). This sign is well defined: \((-2)^j=1\bmod B_j\); if a prime of \(B_j\) made \((-2)^t=1\), the order would divide \(\gcd(t,j)=1\), giving the excluded prime 3. The identity at \(t,-t\) gives ratio \(-(-2)^{-t}\), with Jacobi sign \(-1\): \(-1\) has sign \(-1\) since \(B_j\equiv3\bmod4\), and \(-2\) has Jacobi sign \(+1\) because all its local orders divide the odd \(j\). Therefore **exactly half** of the \(\varphi(j)\) classes have negative sign, also for composite \(j\) or \(B_j\).

Suppose an odd prime \(\ell>3\) divides \(n+j\), \(\gcd(\ell,j)=1\), and \(\epsilon_j(\ell\bmod j)=-1\). For \(D_\ell=(2^\ell+1)/3\), we have \((D_\ell/B_j)=-1\). Quadratic reciprocity with Jacobi symbols gives \((-B_j/D_\ell)=(D_\ell/B_j)=-1\), since \(B_j\equiv3\bmod4\) and these integers are coprime. Thus some prime \(p\mid D_\ell\) of odd valuation in \(D_\ell\) has \((-B_j/p)=-1\). It has exact order \(\ell\) for \(-2\) (order one would give \(p=3\), which does not divide \(D_\ell\)); \(-2\) is a square because \(\ell\) is odd. If such a prime aligns in Band 2, it certifies the full discriminant by the offset identity. Unlike §1, the useful sector is now the character attached to \(-B_j\), not necessarily \(p\equiv3\bmod8\). This remains an existence result without size-band alignment.

For \(j=5\), \(B_5=11\) and the negative exponent classes are \(2,4\bmod5\); for \(j=7\), \(B_7=43\) and they are \(2,3,6\bmod7\). For example \(n=841,\ j=5,\ \ell=47\) has an aligned exact-order prime \(p=283\) in the required sector. This proves that allowing different offsets can genuinely bypass the obstruction in the failure note. Of its five example degrees, \(49,841,3481\) use offset 5 at \(19,283,1163\), respectively; \(6241\) uses offset 7 at \(2273\) (even order 568, but \(-2\) is still a square, so the basic identity applies). The smallest miss \(25\) has no unit-nonsquare Band-2 probe at all, but at \(p=7\) it is in Band 3 and the actual scaled resultant is \(3\bmod7\). These examples confirm the switch in strategy, not novelty of the individual degrees. The offset selector still has no universal theorem guaranteeing an aligned prime.

**A stronger candidate existence result without choosing \(\ell\).** Suppose every prime factor of \(j>1\) is \(1\bmod4\), and \(\gcd(s,j)=1\). Set \(N=(s^2+j)/2\), which is odd since \(j\equiv1\bmod4\). Then \(N\bmod j=2^{-1}s^2\bmod j\), a unit. On these classes the pairing \(t\mapsto-t\) preserves the image of the square map (there is a square root of \(-1\) modulo \(j\) by prime-power lifting and CRT). All fibers of the square map on units have the same size. Therefore **exactly half of the coprime root classes modulo \(j\)** satisfy \(\epsilon_j(N)=-1\). On these classes, without assuming \(N\) prime or choosing any divisor of \(N\), reciprocity gives
\[
 \left(\frac{-B_j}{(2^N+1)/3}\right)
 =\left(\frac{(2^N+1)/3}{B_j}\right)
 =\epsilon_j(N)=-1.
\]
The prime 3 cannot account for the sign: when \(j\equiv1\bmod6\), \(3\nmid N\) since \(s^2\) is 0 or 1 modulo 3; when \(j\equiv5\bmod6\), \(B_j\equiv2\bmod3\) so \((-B_j/3)=+1\). Consequently a prime \(p>3\) of odd valuation in \((2^N+1)/3\) lies in the negative sector and its order divides \(N\). This is a genuine pointwise prime-candidate guarantee for those root classes; its alignment remains unproved. For \(j=5\) the corresponding roots are \(s\equiv\pm2\bmod5\); for \(n=49\), \(N=27\) and \(p=19\) supplies the alignment (order 9).

Even the aggregate theorem does not place a prime in the band. At \(s=57\), \(n=3249\), offset \(j=5\) has \(N=1627\) prime in the negative residue class \(2\bmod5\), so the theorem forces a negative-sector prime of order 1627. Every such prime satisfies \(p\ge 2\cdot1627+1=3255>n\). Thus **no** prime in the aggregate offset-5 atom can align there, even though the original inverse offset 1 at \(p=11\) works.

## Verification and remaining obligation

The Lean module verifies the mod-8 arithmetic, good-characteristic exact order, sector product, inverse and general offset geometric nonsquareness and cofactor inequalities. The integral Möbius/parity and full discriminant assembly above are mathematical prose, not a Lean endpoint.

```sh
python3 Yamamura/Research/check_inverse_order_atoms.py
lake env lean Yamamura/Research/InverseOrderAtoms.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

Lean 4.36.0/Mathlib 4.36.0: verifier build of 5,908 jobs, both replays, eight unit tests; seven direct and 4,664 transitive imports. Python 3.12.16: 180 atom residues, 3,414 offset-class signs, 100 aggregate signs, eight actual resultant replays, the five inverse misses and the aggregate size obstruction.

No universal inverse-order selection is possible. For the degrees ruled out in the companion failure note, an adaptive selector must allow exponents other than \(-1\), or use another leading band and a new pointwise argument.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.InverseOrderAtoms` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (5,908 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.InverseOrderAtoms` compiles under Lean 4.36 and is kernel-checked: the mod-8 residue forcing of `Φ_{2d}(2)`, exact order-d roots of the atom, the inverse offset geometric criterion, parity-product arithmetic, and cofactor equivalences. Registered as graph node `inverse-order-atoms-input`. Integral Möbius/Jacobi assembly and the complete discriminant argument remain unformalized.
