# Formal local-square obstruction for the actual Q3 discriminants

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1) ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7642971269)), [#573](https://github.com/porarrirr/yamamura-conjecture/pull/573), [#693](https://github.com/porarrirr/yamamura-conjecture/pull/693). No change to Target, route, graph, or verifier.

The minimum claim is not new on paper: #573 proves that any fixed finite bank misses whole blocks, also at 2, and proves its bounded-gap and density versions. The new contribution here is the kernel-checked bridge from the simultaneous recurrence to **the discriminant of the actual fixed truncated-log polynomial at every odd prime in the bank**. This is not merely a statement that a supplied monomial would have square resultant.

## Kernel endpoint and explicit return bound

The endpoint is **Yamamura.Research.SimultaneousFirstBand.actual_discr_entire_q3_blocks**. For every finite family of odd primes \(p_i\), integer \(b_i\) with \(p_i\le2^{b_i}\), and \(H>0\), it gives
\[
 H\le k\le H\prod_i (8b_i)
\]
such that the actual discriminant is a square in \(\mathbb Q_{p_i}\) for all \(i\), simultaneously for **every** odd square \(s^2\) in
\[
 \tfrac32\,2^k\le s^2<\tfrac74\,2^k .
\]
The explicit odd-root construction verifies that the returned blocks are nonempty once the dyadic index is at least eight. The degree prime case \(p_i\mid s\) is allowed. No logarithmic independence or search is an input. The endpoint proves arbitrary late missed blocks; the stronger bounded-gap and density statements in #573 remain paper results.

The implementation has three parts.

1. **SimultaneousFirstBand.lean** samples the multiples \(0,H,\ldots,H\prod_i (8b_i)\) at frequencies \(\log 2/\log p_i\), proves the finite box recurrence with real floors, and derives explicit powers \(p_i^{e_i}\) satisfying \(7p_i^{e_i}\le8\cdot2^k\) and \(7\cdot2^k\le8p_i^{e_i}\). The half-open block lies in \([p_i^{e_i},2p_i^{e_i})\). It then proves the valuation of the actual finite lcm and the modular monomial identity, with a nonzero coefficient, for every degree in the block.
2. **FirstBandLocalSquare.lean** proves the exact Sylvester determinant reduction with degree padding. With \(n-1=2m\), the critical resultant reduces to \(c^{2m}\ne0\) for the surviving coefficient \(c\). The p-adic lift is Hensel applied to \(X^2-u\) at a representative of \(c^m\); the derivative is a unit because \(p\) is odd and \(c\ne0\). Reduction does not assume the critical polynomial is separable over the residue field.
3. **FirstBandDiscriminant.lean** identifies the actual \(F_n\) from the fixed Target, its leading coefficient \(1/n\) and derivative \(1+\cdots+X^{n-1}\). It proves that the cleared critical resultant differs from the discriminant by a square factor at odd-square degrees, using the exact sign. It combines the preceding theorems without changing the target declaration.

## Consequence for fixed Hasse-probe lists

There is also a paper consequence for the two trace forms \(U,V\) of #693. Throughout one of these escaped blocks, the reduced cleared polynomial is a monomial unit in the critical algebra at every selected odd prime. The coranks of \(U,V\) are the degrees of \(\gcd(S_n,(1-X)A)\) and \(\gcd(S_n,A)\), respectively, where \(A=L_nF_n\). They are at most one and zero respectively, **even when \(p\mid n\)**, because \(S_n(0)=1\) and the only possible additional gcd from \(1-X\) is linear. The determinant is locally square by the kernel endpoint, so the local odd-place formula of #693 makes both Hasse signs \(+1\). Its unconditional product for \(U\) is \(-1\) over all odd primes. Therefore a place outside the chosen bank must carry the negative sign. If the rational discriminant were square, such a place would have to be a genuine collision (corank at least two). This does not rule out that square-compatible collision.

In particular extending the fixed list with these local Hasse tests cannot fix the pointwise gap. One must force a degree-dependent place to give a rational nonsquare without cancellation, or derive a global obstruction. Neither a finite bank nor the existence of a single negative Hasse sign does that.

## Replay

    python3 Yamamura/Research/check_simultaneous_first_band.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The Python 3.12 standard-library replay checks exact whole-block inequalities at three fixed indices and separate modular Sylvester controls at 25 and 49, including ramified odd-place cases. There is no degree sweep. At 2 the published repo argument is the mod-8 product in #573/#693; this PR's kernel endpoint covers the odd-prime portion only.
