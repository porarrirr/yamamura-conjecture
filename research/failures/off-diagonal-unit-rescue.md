# An actual angular square in the off-diagonal unit-twisted lane

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7572883742)), [#471](https://github.com/porarrirr/yamamura-conjecture/pull/471), [#508](https://github.com/porarrirr/yamamura-conjecture/pull/508). Refutation research. This tests the stronger rescue criterion suggested by the second reciprocity equation. It does not refute Yamamura's conjecture.

## Auxiliary statement refuted

For an actual strict-Q3 odd square, suppose a prime above its degree has exactly two depth-one stationary roots in distinct cubic labels. Let \(A_p\) be the cubic dyadic-ratio contribution and \(B_p\) the independent norm-one unit-ratio contribution as in #508. The stronger claim tested is that the angular unit is nonsquare if both lanes are nonzero and distinct, and the twisted ratio marks the column at a nonzero dyadic contrast. All these hypotheses hold below, but the angular unit is a square and the rational valuation is even.

## Actual rank-two obstruction

Take \(n=7137^2=50936769\) and \(p_0=67915693=4(n/3)+1\). Use the real diagonal cubic \(E\) of conductor \(f=793=13\cdot61\) from #471; the character label is the class modulo 3 of \([a]_{13}+2[a]_{61}\). With \(\gamma=-9\eta_0-7\eta_1-8\eta_2\) the dyadic contrast is \(101\). Its norm has absolute value 512 and it has one dyadic support. Use the global unit
\[
 u=N_{\mathbb Q(\zeta_f)^+/E}\!
      \left(\zeta_f^{-1}\frac{1-\zeta_f^3}{1-\zeta_f}\right).
\]
The ratio and its inverse are integral geometric sums (use the inverse of 3 modulo \(f\) for the inverse); the phase \(\zeta_f^{-1}\) makes it real. The norm is a unit. Its conjugates are the products of these phased ratios over one representative of each inverse pair in the corresponding diagonal coset.

The complete station set at \(p_0\) has two linear roots of order \(n/3\), in labels 0 and 1, both of depth one. The split nonstationary product is 54541366, the depth-one digits are 43337472 and 23607830, and the complete nonsplit product is 54164646 (nonzero). The total angular unit is \(62895789=33669152^2\bmod p_0\), so the actual discriminant is a square in \(\mathbb Q_{p_0}\).

For the primitive \(f\)-th root obtained from \(5^{(p_0-1)/f}\), the residues of \(u,\sigma u,\sigma^2u\) are **6792709, 45954473, 27044577** with quadratic signs \(+,-,-\). The two active labels give
\[
 A_{p_0}=101,\qquad B_{p_0}=110,\qquad A_{p_0}+B_{p_0}=011.
\]
The last vector meets the original contrast \(101\) at index 2. No constant shift or arbitrary squareclass is used. Conjugating \(u\) rotates \(B_{p_0}\) through the three nonzero even triples, while the angular unit and \(A_{p_0}\) stay fixed. The three nonzero comparisons of lane orientation therefore all occur at this same angular-square column. The unit signature is genuinely nontrivial, and \(A_{p_0},B_{p_0}\) are independent for the displayed unit. This does not cover the narrower fully cyclotomic-split or prime-conductor case.

## What the remaining unit equation imposes

For the seven lower columns of #471, in increasing prime order, the actual new unit bits are
\[
 110,\ 101,\ 110,\ 110,\ 101,\ 000,\ 000.
\]
Their sum is \(110\). The original lower sum is also \(110\). Remove these lower contributions and the specific angular-square column at \(p_0\). The residual right-hand sides are
\[
 R_A=101+110+101=110,\qquad R_B=110+110=000.
\]
All sums are componentwise XOR. Since \(u/\sigma u\) has visibly nonzero residue signature at \(p_0\), its conjugates span the norm-one unit plane by the cubic argument in #508. Thus the unit-ratio balance vanishes here for every unit, not just for the displayed one.

At least one further above-degree column is forced. If a single further prime contributes all the residual, its unit Kummer signature must be trivial. Indeed \(A_p\ne0\) forces a nonconstant occupancy column, and pairing its cyclic translates with a nonzero even sign triple cannot vanish at all three indices. For a column of size one this is cyclic rotation; for a column of size two use its complement, since the ratio triple has even parity. If every remaining contributing column is unit-visible, at least two are required; with exactly two their \(B\) vectors agree and are nonzero, while their \(A\) vectors differ. This constrains actual remaining primes, not their rational parity or angular units. The degree itself is already nonsquare at 11.

## Reproduction and open constraint

- New residues and sums: Python 3, Yamamura/Research/check_diagonal_unit_twist.py. Add --below for all 132,667 candidate sieve checks (python-flint).
- For the fixed old stationary digits and complements not re-derived by the new Python script, see the exact code and commands in [the pinned #471 failure record](https://github.com/porarrirr/yamamura-conjecture/blob/e988a0a99983543e501eece162eb1aaa6a94a6e5/research/failures/diagonal-signed-pair-local-square.md). The new replay credits those inputs, not the new unit data.
- The new Lean module checks the three Euler signs with proved modular powering, the exact total square, and the arithmetic of the independent parity vectors. The field identification, actual norm and Hilbert bridges are not Lean endpoints.

A remaining route would have to control the actual unit-trivial sector or the residual multi-prime cancellation, rather than declare every doubly marked/off-diagonal prime a nonsquare. The conjecture for all Q3 odd squares remains unproved.

## Lean verification status

`Yamamura.Research.DiagonalUnitTwistObstruction` compiles under Lean 4.36 and is kernel-checked: binary modular powering Euler sign certificates for the independent cyclotomic unit, exact total angular square arithmetic, strict quartile bounds, off-diagonal two-lane residual arithmetic, and the finite signature detection lemma — the simultaneous gamma/unit cut input. Registered as graph node `diagonal-unit-twist-obstruction-input`. Cyclotomic unit identification and reciprocity bridges remain paper arguments.
