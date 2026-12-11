# Doubled precision on the entire mixed ramified quotient

Refs #1, #40, #293, #309, #313, #329, #333, #374, #378, #384, #386, #387. This is a mixed *ring* congruence and repetition of the entire truncated cokernel, not priority on ramified transfer, the fractional pointwise tame comparison, or the ordinary truncated Smith prefix. No target, result, graph, workflow or verifier change.

## Exact congruence

Let \(p\) be prime, \(M>1\) prime to \(p\), \(e=\lfloor\log_p M\rfloor\), \(n=M p^J\), and \(0\le r<J\). Put \(t=J-r\), \(H_b(X)=\sum_{k=1}^b X^k/k\), \(A=p^{e+J}(1+H_n)\), and
\[
 C=p^{e+r}H_{M p^r}+p^{e+J},\qquad
 Q_j(X)=S_M(X^{p^j}),\quad S_M(Z)=1+Z+\cdots+Z^{M-1}.
\]
Thus \(Q_j\) is the **entire** nonidentity tame packet: the roots of \(X^{M p^j}-1\) other than the pure \(p\)-power roots. Work over \(\mathbb Z_p[X]/Q_J\). Then
\[
 \boxed{ A(X) \equiv C(X^{p^t})\pmod {p^{P}},\qquad P=e+2r+2. }
\]
This is an integral coefficient congruence in the monic remainder basis; just evaluating at the distinct characteristic-zero roots would not prove it because the mixed quotient need not be the product of its maximal integral orders. For \(J\ge 2r+2\) the constant in \(C\) disappears at this precision.

**Proof.** The terms with exponent divisible by \(p^t\) are exactly the substituted \(p^{e+r}H_{M p^r}\). In an omitted layer \(k=p^h i\), where \(h<t\), \(p\nmid i\), put \(L=J-h\), \(W=X^{p^h}\). Before its common factor \(p^{e+L}\), the layer is
\[
 U_L(W)=\sum_{\substack{1\le i\le M p^L\\p\nmid i}} W^i/i.
\]
In \(\mathbb Z_p/p^L\), the reciprocal is periodic with period \(p^L\) on unit residues (and we set its coefficient to zero on nonunits). Splitting into \(M\) complete blocks gives
\[
 U_L(W)\equiv
 \left(\sum_{\substack{1\le u\le p^L\\p\nmid u}}W^u/u\right)
 S_M(W^{p^L})\pmod{p^L}.
\]
The last factor is \(Q_J(X)\) for **every** omitted layer. Thus the layer contributes zero in the mixed monic remainder basis modulo \(p^{e+2L}\). Since \(L\ge r+1\), summing gives the stated precision. This does not require complete tame splitting, nor any assumption on root depths. The ordinary raw polynomial coefficient precision is only \(e+r+1\).

## The first mixed correction, not just a lower bound

Let \(L=r+1\), \(W=X^{p^{t-1}}\), \(T=W^p\), \(Z=W^{p^L}=X^{p^J}\), and put
\[
 D_p(W)=\sum_{u=1}^{p-1}W^u/u^2,\qquad E_M(Z)=\sum_{v=0}^{M-1}vZ^v.
\]
There is a short formula for the first surviving mixed digit. In the same quotient, modulo \(p^{P+1}\),
\[
 A-C(X^{p^t})\equiv -p^P D_p(W) S_{p^r}(T) E_M(Z).
\]
Indeed the first omitted layer can be expanded one order further: for \(p\nmid u\),
\((u+p^L v)^{-1}=u^{-1}-p^L v/u^2\pmod{p^{2L}}\).
Its zeroth term retains the exact geometric annihilator. Its first correction separates into the two sums over \(u,v\). For the sum of \(u^{-2}W^u\) over the first \(p^L\)-block it suffices to reduce modulo \(p\); regrouping in blocks of length \(p\) gives \(D_p(W)S_{p^r}(T)\). All further omitted layers start at \(p^{P+2}\), and \(e+3L\ge P+1\), so no additional denominator expansion affects the displayed digit.

In particular, at a mixed root with residue \(\alpha=\overline W\ne1\), the divided error reduces to
\[
 \overline{p^{-P}(A-C(X^{p^t}))}
 =-\frac{M}{\alpha^p-1}D_p(\alpha).
\]
Use \((Z-1)E_M(Z)=M\) at nonidentity \(M\)-th roots and the geometric formula for \(S_{p^r}(T)\); the denominators are units and the two \(\alpha^{p^L}-1\) terms cancel. Thus the mixed precision is exact at every such place where the finite dilogarithm is nonzero. This also supplies a corrected seed at height \(r+1\) for one more digit using only a short reciprocal-square polynomial and two geometric factors, rather than all denominators in that larger seed. Since this is a polynomial in the height-\(r+1\) variable, one may repeat its smaller multiplication block \(p^{J-r-1}\) times at precision \(P+1\). This can resolve a boundary pivot of depth \(P\) that was not identified by the uncorrected prefix. For a prescribed precision \(k\), the uncorrected mixed seed already needs only \(r\ge\max(0,\lceil(k-e-2)/2
ceil)\), when this \(r<J\), instead of the raw \(r\ge k-e-1\).

## Entire repeated Smith prefix, and determinant transfer

By unique exponent-class decomposition \(X^i Y^k\) with \(0\le i<p^t\) and \(Y=X^{p^t}\), the quotient by \(Q_J=Q_r(X^{p^t})\) is free over \(\mathbb Z_p[Y]/Q_r(Y)\) in exactly \(p^t\) blocks. Multiplication by the substituted \(C\) is the direct sum of \(p^t\) copies of multiplication by \(C\) on the smaller mixed quotient. So after reduction mod \(p^P\), the entire mixed multiplication cokernel is the direct sum of \(p^t\) copies of the seed cokernel. If \((s_i)\) are the seed elementary divisor exponents (including infinity), the multiset \(\min(s_i,P)\) repeats exactly. This includes simultaneous and deep singularities, but a truncated entry equal to \(P\) is not pronounced exact.

If the seed is nonsingular and the **largest** seed pivot valuation is \(<P\), then the ratio of the two mixed determinants (full determinant divided by the seed determinant to the \(p^t\)-th power) lies in \(1+p\mathbb Z_p\). Indeed conjugate the reference matrix to the repeated block matrix over \(\mathbb Z_p\); its inverse has denominator exponent below \(P\) by Smith form. Multiplying the matrix error by that inverse makes an identity perturbation modulo \(p\), giving the determinant ratio. In particular, for odd \(p\) the mixed squareclass transfers. Importantly, the determinant itself can be 0 modulo \(p^P\) even when no pivot is unresolved.

The same congruence applies to any monic divisor of \(Q_J\) as well. For a genuinely mixed conductor \(c p^h\), \(c>1\), when \(h>t\) the defining polynomial is exactly \(\Phi_{c p^{h-t}}(X^{p^t})\), so this is an individual lower-wild-height Smith repetition, not just a tame-root comparison. For \(h\le t\) one can work with the grouped packet \(\Phi_c(X^{p^t})\), not assign the full \(p^t\)-fold multiplicity to any individual shell there.

## Pure branch: weaker rootwise bound, not a pure packet congruence

At a pure \(p\)-power root \(x\) of order dividing \(p^J\), an omitted layer's \(W=x^{p^h}\) has order dividing \(p^L\). Put \(a=\lfloor L/2\rfloor\). If \(a=0\) use the trivial integral bound. Otherwise repeat the block split modulo \(p^a\), now with \(M p^{L-a}\) blocks. When \(W^{p^a}\ne1\), the geometric sum is zero; when \(W^{p^a}=1\), it is the multiplier \(M p^{L-a}\), divisible by \(p^a\). So \(v_p(U_L(W))\ge a\) in the local field. Consequently the pointwise comparison on the pure branch has precision at least
\[
 P_{\rm pure}=e+r+1+\lfloor(r+1)/2\rfloor.
\]
This is not coefficientwise in the integral packet \(S_{p^J}(X)\); it can be checked in the separate cyclotomic integer rings. See the companion failure record.

If all \(C(y)\) at the \(p^r\)-th roots (including 1) have valuation below this pure precision, the ratio of the pure determinants is also a 1-unit. The map \(x\mapsto x^{p^t}\) has \(p^t\) preimages per point and \(p^t-1\) at 1 after deleting the global identity. Thus the seed pure norm is raised to an odd power, while the extra identity value has even exponent. Combining the two conditions yields a finite comparison of actual rational discriminant squareclasses at \(p\) for odd square degrees. The identity value must not be assumed to be a unit in general.

## Strict controls and singular towers

* The checker compares 68 mixed quotient congruences, with actual failure one digit above \(P\) in every case, and exact agreement with the signed next-digit formula. The raw coefficient polynomial fails already one digit beyond \(e+r+1\). It independently checks multiplication on random vectors in the staggered basis and direct truncated Smith diagonalization.
* At \(M=9,p=37,r=1\) the actual seed mixed quotient has 259 unit pivots and **37 pivots of depth 1**. Its determinant therefore already vanishes modulo \(p^4\), but the maximum pivot is 1 and transfer is determined. The \(r=0\) raw precision is 1, insufficient to transport the singular pivot at depth 1; the doubled mixed precision is 2 and transports it. At n=12321 the exact rational discriminant valuation is \(-23{,}269\), independently following from the mixed depth and pure unit. This is not first coverage of this degree (see #293/#387).
* **Singular towers, including Q3 instances recovered from the one-digit singular boundary.** When \(p>M=s^2\), \(r=0\), and the exact tame norm of \(H_M\) has valuation 1 while \(H_M(1)\) is a unit, the mixed maximal Smith valuation is 1 and \(P=2\). The entire mixed normalized valuation is exactly \(p^J\) for \(J\ge2\), while the pure block is a unit already at precision 1. For even \(J\) the full rational discriminant has exact valuation
  \(J-J(Mp^J-1)+p^J\), hence odd. This does not use an unstripped Legendre character, which is zero here. Exact small seed resultants verify \((s,p)=(5,5741),(7,394367),(5,169991),(7,348419)\) with first displayed strict-Q3 exponents \(J=2,2,8,10\), respectively. For the first two, the degrees are 823,977,025 and 7,620,741,203,761. Trial division independently certifies these seed primes. Each tower has infinitely many strict-Q3 members by the irrationality of \(\log_2 p\) and density of its rotation. These are explicit singular local witnesses, not a pointwise theorem for all Q3 degrees or a claim of first degree coverage.

## Verification and handoff

```sh
python3 -m pip install python-flint==0.9.0
python3 Yamamura/Research/check_mixed_ramified_descent.py --extended
lake exe cache get
lake env lean Yamamura/Research/MixedRamifiedDescent.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

Lean 4.36.0 ordinary project verifier PASS (4,196 jobs, both kernel replays, eight tests; eight direct and 3,394 transitive imports for the new module). Lean verifies the modular reciprocal periodicity and factorization in \(\mathbb Z/p^L\), common mixed annihilator, inverse block correction, weighted geometric factor, exponent precision bound, exact remainder in each expanded exponent class, and determinant identity-perturbation unit transfer. The assembly with actual rational harmonic coefficients, Smith modules and pure norm comparison is the paper proof and exact Python/FLINT checks. Python 3.12.16 / python-flint 0.9.0: the full extended exact replay took 10.25 s and 30,556 KiB peak RSS. The remaining essential gap is to choose a ramified or unramified prime whose retained tame/pure squareclass is nonsquare at *each* prescribed remaining Q3 square; finite prefix repetition is not a witness selector.

## Lean verification status

`Yamamura.Research.MixedRamifiedDescent` compiles under Lean 4.36 and is kernel-checked: periodic reciprocal blocks, the common mixed geometric annihilator of all discarded denominator layers, reciprocal correction, the weighted geometric factor, exact expanded monic remainders, and determinant unit transfer. Registered as graph node `mixed-ramified-descent-input`. The local-field precision assembly and the exact numerical towers remain unformalized.
