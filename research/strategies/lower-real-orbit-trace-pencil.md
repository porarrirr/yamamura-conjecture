# Exact real orbit depths from a fixed-subfield norm pencil

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7656534515). This develops the Gaussian-period trace cuts of #831 into a test for **actual lower contact**, rather than just full real fibre coverage. It uses the polynomial-content principle of #552, but with trace-dual coordinates over the fixed **real** subfield, rather than Euler/Hermite rows of a relative binomial basis. Related support cuts: #340, #655, #658. Target and proof graph unchanged.

## Coordinate content at a prescribed real Frobenius subgroup

Let $K=\mathbb Q(\zeta_d)$ for odd $d>1$, $L=K^+$, and $p$ an odd prime not dividing $d$. Let $D=\langle\operatorname{Frob}_p\rangle$ in $\operatorname{Gal}(L/\mathbb Q)$, of order $f$, and $M=L^D$ of degree $t$. Thus $p$ splits completely in $M$ and each of its real places $Q$ has a unique unramified degree-$f$ lift $P$ in $L$. Put $y=\zeta_d+\zeta_d^{-1}$, $w=y^2$. The residue of $w$ generates the residue extension: $w-2=\zeta_d^2+\zeta_d^{-2}$ is the real generator for the primitive root $\zeta_d^2$, and equality of two such traces forces equality or inversion of the roots. It has precisely $f$ Frobenius conjugates.

For any nonzero integral $B\in L$, define
$$
 \tau_j=\operatorname{Tr}_{L/M}(w^j B),\qquad 0\le j<f.
$$
At every $Q\mid p$,
$$
 v_P(B)=\min_{0\le j<f}v_Q(\tau_j).                 \tag{1}
$$
Indeed dividing $B$ by its exact power of $p$ leaves a nonzero residue. The powers of $w$ are a basis of the finite residue extension and its trace pairing is nondegenerate. The divided traces do not all vanish. The other inequality follows immediately from integrality. Formula (1) works without a bound on depth and without a tame-degree assumption beyond unramifiedness of the cyclotomic field.

Put
$$
 {\cal N}(T)=N_{M/\mathbb Q}(\tau_0+\tau_1T+\cdots+\tau_{f-1}T^{f-1})
    \in\mathbb Z[T].
$$
Over $\mathbb Z_p$, the factor at each split real $Q$ has coefficient valuation exactly $v_P(B)$. Polynomial content is multiplicative over a DVR (reduce the scaled primitive factors to nonzero polynomials over the residue field). Thus
$$
 v_p(\operatorname{cont}{\cal N})
      =\sum_{P\mid p}v_P(B),\qquad
 v_p(N_{L/\mathbb Q}B)=f\,v_p(\operatorname{cont}{\cal N}).       \tag{2}
$$
The same proof holds for *simultaneous* depths of several elements of $L$: concatenate their trace-coordinate lists in a single pencil. The local minimum of the concatenated list equals the minimum of their depths **at the same** $P$. It is not the minimum of the separate rational norms.

One may compute coefficient content, or use scalar norm evaluations at $t(r-1)+1$ distinct inputs modulo $p$, where $r$ is the concatenated list length. After dividing the norm polynomial by its local content, at least one evaluation stays nonzero modulo $p$ by the degree bound. Taking the gcd of the scalar values then recovers the exact same-place sum of minima, including all depths, not just common support. For instance in $\mathbb Q(\sqrt5)$ at 11 the separate norms of $\sqrt5-4$ and $\sqrt5+4$ are divisible by 11, but their sum has norm $-20$; their vanishing places were different. The first few traces or evaluations already suffice whenever their norm gcd has no candidate prime.

## Exact pooling, including the wrong Frobenius sector

In fact fix the subgroup $D$ **before** choosing $p$. Let $C_p$ be the actual decomposition subgroup in $L/\mathbb Q$, with $g=|C_p|$, and put $h=|C_p\cap D|$. Then a place $Q$ of $M$ above $p$ has residue degree $g/h$, with $f/h$ places of $L$ above it, each of relative residue degree $h$. The same construction gives the exact formula
$$
 v_p(\operatorname{cont}{\cal N}_D)
   = \frac{g}{h}\sum_{Q\mid p}\min_{P\mid Q} v_P(B).             \tag{3}
$$
Indeed the reductions of $1,w,\ldots,w^{f-1}$ are a basis of the entire relative **product** of residue fields at $Q$. The values of $w$ in the relative étale algebra are distinct under its $f$ geometric embeddings, so the power-basis change matrix is Vandermonde with nonzero determinant. The product trace pairing is nondegenerate. Scaling by the least depth now ensures the vector is not identically zero in that product. In the polynomial norm, each residue-place content is counted $g/h$ times; for example one can verify this after the unramified extension splitting $M$ at $p$. This proves (3) at any odd unramified prime.

If $D\subseteq C_p$, this reduces to division of the rational norm valuation by $f$; for odd $f$ it preserves parity. If $D$ has odd prime order and is **not** contained in $C_p$, a positive valuation of the content requires simultaneous contact at every place in a relative $D$-fibre. This is the precise contaminating sector to remove before using a nonsquare integer pencil content as an odd-valuation selector. It is not legitimate to interpret every prime dividing the content as lying in the chosen Frobenius class.

For instance, at the genuine split conductor-7 contact $p=88725463$ the content for trivial $D$ has valuation one, while for the full order-3 real $D$ it has valuation zero: the other two real places over $p$ are units. The checker computes both without treating the split place as an inert one. Taking $D$ to be the relative order-$q$ subgroup in a prime-square upper **geometric** algebra instead shows why the complete geometric fibre cut of #826 makes the corresponding primitive contact pencil silent in relatively split fibres. In the real algebra, alternating orientations can fill the fibre; the Gram test #831 is an independent restriction on precisely that case.

## Actual absence of lower contacts, not merely of full fibre covers

For $n=q^2$, the harmonic value at the lower conductor is $A(\zeta_q)$, with $A=L_nF_n$. Use its real norm $B=A(\zeta_q)A(\zeta_q^{-1})$. Any lower contact forces $B$ to vanish at the corresponding real place, so all the trace coordinates in (1) vanish. If the **complex** order of $p\bmod q$ is odd, then the real degree equals that order; an odd rational contribution can only occur in this sector. Formula (2) recovers precisely that parity from the compressed content. With inversion in Frobenius, $v_P(B)$ is even, as it is a quadratic unramified norm.

For the actual $q=239$ ($q^2$ is strict Q3), the two traces of $B$ and $wB$ alone have norm gcd with no prime above $q^2$, separately for real residue degrees **7, 17 and 119**. These are all the nontrivial real residue degrees. Thus at any above-degree prime of nontrivial odd order modulo 239 the actual lower packet is a unit; this excludes all shared odd lower/upper contact there, not just alternating covers. Any remaining above-degree odd cross-packet cancellation for this degree must occur at $p\equiv1\bmod239^2$, applying relative splitting for the upper contact (#305/#811). Same-packet cancellation and fully split cross-packet cancellation are untouched. The degree itself was already proved nonsquare by other routes. The same two positive traces exclude the actual lower packet at real degrees 107 and 321 for $q=643$, and at degree 169 for $q=677$. These latter cuts are partial: degree 3 at 643 and degree 13 at 677 are not certified here.

### A distinct actual rational witness beyond the degree at $239^2$

There is an explicit prime outside the remaining fully split overlap sector: $p=25169569$ has $p\equiv1\bmod239$, but $p\equiv36329\bmod239^2$. The lower root is $a=4008621$. Exact reduction of the **full** harmonic polynomial gives
$$
 \gcd_{\mathbb F_p[X]}(F_n(X),X^n-1)=X-a.
$$
The Teichmüller lift is $100335999039790\bmod p^2$; direct harmonic summation there gives $p\cdot12611521\bmod p^2$. This is depth exactly one at a single geometric contact, so $v_p(\operatorname{disc}F_{239^2})=1$. The upper sector is also excluded independently by the relative Frobenius lift criterion of #305/#811. The complementary regular norm is $20416196\bmod p$, giving discriminant leading unit $700700$. There is one odd-depth line, so the rational-$F_n$ trace Hasse sign is the regular-unit character, $+1$; twisting by $1-X$ changes it by $\chi_p(1-a)=+1$ because the full twist norm is $n=q^2$. For the trace weights $A=L_nF_n$ used in #693, $\chi_p(L_n)=-1$ and the pair is $(-,-)$. Thus this isolated witness does not by itself force an unequal sign ratio; its odd valuation is what rules out rational squareness. This is an above-degree odd valuation certificate, not just a local nonsquare unit or a claim that the degree was previously unresolved.

The integer calculation uses the fixed-field Gaussian period basis as in #831. For prime $q$, the period sums over cosets of the full inverse-paired subgroup give an integral basis because $\zeta_q,\ldots,\zeta_q^{q-1}$ are an integral basis before taking invariants. The multiplication table counts pairwise exponent sums; the determinants use fraction-free elimination. Rational harmonic coefficient denominators only contribute primes at most $q^2$ and are removed. Positive control: the known actual above-degree split $q=7,p=88725463$ lower contact from #655 has valuation one in the real norm. A separate split polynomial example tracks unequal minimum depths and confirms that the pencil content adds their individual minima.

Replay Yamamura/Research/check_lower_real_orbit_pencil.py with python-flint 0.9. The optional --extended flag runs the intermediate degree 7 at 239 and other larger determinant cases. Lean checks the polynomial evaluation root-count implication for a common coordinate factor, and finite-sum valuation arithmetic; the local trace and Gauss content arguments are written. The arbitrary-degree obstruction is not solved. The next concrete task is to force an odd upper witness in a class excluded from lower support, or resolve the remaining fully split overlap rather than just enlarge the finite list.
