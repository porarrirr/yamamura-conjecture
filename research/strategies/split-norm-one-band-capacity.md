# Norm-one compound cuts in the below-degree split sector

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7580862500)), #138, #154, #441, #551 and #556. The exterior-product idea and rank-to-determinant divisibility are prior. The new use is a **joint same-degree norm-one pair** in the remaining split below-degree prime-square regime, plus a smaller exact compound evaluation. This works at actual leading bands, not on the above-degree fibres of #441.

## Strict capacity and the joint certificate

Let \(n=q^2\) for an odd prime \(q\ge5\), and consider a probe prime \(p\le q^2\), \(p\ne q\), with
\[
 p^e\le q^2<p^{e+1},\qquad b=\lfloor q^2/p^e\rfloor<p.
\]
Write \(R_q,R_{q^2}\) for the two actual denominator-cleared conductor norms. For a prime appearing with odd valuation in both, the tame residue degrees are odd, and each conductor supplies an orbit of zeros in the leading harmonic polynomial. Its nonzero roots are those of the monic rational polynomial
\[
 P_b(X)=b\sum_{j=0}^{b-1}\frac{X^j}{j+1}.
\]
All coefficients reduce at \(p\). If \(f=\operatorname{ord}_q(p)\) and \(f_2=\operatorname{ord}_{q^2}(p)\), the two disjoint irreducible orbits require \(f+f_2\le b-1\). The two orders differ by a factor \(q\) or are equal; the former is impossible because \(b-1\le q-2\) as in #556. In the equal case \(f=1\) is impossible since it would give \(q^2\mid p-1\). Thus \(f=f_2\ge3\) is odd and \(p^f\equiv1\bmod q^2\).

Since \(q\nmid p-1\), the product of the \(f\) roots in **each** such orbit is 1: the geometric exponent \((p^f-1)/(p-1)\) is divisible by \(q\) or \(q^2\) as needed. Both monic factors have constant \(-1\). If \(b-1=2f\), they exhaust \(P_b\) and its constant would be 1, contradicting \(P_b(0)=b\not\equiv1\bmod p\). Hence \(2f<b-1\). If the complementary degree is one, its constant is \(b\), so it forces the additional root \(-b\). This gives the immediate Band-7 obstruction and the linear-complement check in Band 8.

Let \(C_b\) be the companion matrix of \(P_b\), dimension \(m=b-1\), and let \(E_k(\lambda)\) be the determinant of its \(k\)-th exterior power minus \(\lambda I\). Statements of divisibility refer to any of the integer clearings below with denominators supported at primes \(\le b\). Two disjoint norm-one \(f\)-orbits yield independent wedge eigenvectors of \(\Lambda^f C_b\) with eigenvalue 1; their union yields one in \(\Lambda^{2f} C_b\). This remains true when other factors are repeated: eigenvectors for the distinct roots of these two orbits are independent, and can be extended to a basis. Row reduction modulo \(p\), followed by lifting an invertible row matrix, therefore gives the two conditions
\[
 p^2\mid E_f(1),\qquad p\mid E_{2f}(1).
\]
They are necessary, not sufficient. Near saturation the second test can use complementary degree \(m-2f\): the product of all roots is \(T=(-1)^m b\), so the complement must have product \(T\). Likewise \(E_k(1)\) can always be replaced by the analogous complementary test at \(T\) (same multiplicity/nullity valuation bound since the two coordinate changes are unit at \(p\); equivalently choose the smaller compound via inverse transpose and the exterior pairing). For \(k=m\) the condition is simply \(p\mid T-1\).

The integers used are nonzero. In characteristic zero the coefficients of \(P_b\) are positive and strictly decreasing, so all its roots have modulus \(>1\): multiply \(P_b(z)\) by \(1-z\) and use the triangle inequality on the positive coefficient differences; equality on \(|z|=1\) forces \(z=1\), which is not a root. No nonempty subset product can equal 1. A complementary subset product equal to \(T\) would likewise give product 1 for its nonempty missing subset. Thus for **any fixed finite set of digits** only finitely many primes \(p\) can occur in this remaining collision sector, and each such \(p\) allows only finitely many \(q\) because \(q^2\mid p^f-1\) and \(f\le(b-1)/2\). This is an effective pointwise exclusion for all sufficiently large prime roots in any fixed digit range, not a density statement. It says nothing about the simultaneous moving range of unbounded digits.

## A compact determinant for exact evaluations

Index the exterior basis by increasing \(k\)-subsets \(S\) of \(\{0,\ldots,m-1\}\). When \(m-1\notin S\), the companion wedge column has one term \(S+1\), with coefficient 1. Thus the left kernel equation at target \(\lambda\) demands \(v_{S+1}=\lambda v_S\). The subsets organize into translation chains, each beginning at a subset with minimum 0 and ending at a subset with maximum \(m-1\). Eliminate the equations along each chain using pivots 1, leaving a system on just the \(\binom{m-1}{k-1}\) bottom coordinates, rather than \(\binom{m}{k}\) exterior coordinates. Each terminal equation is the companion's last-column expansion with \(v_T\) replaced by \(\lambda^{\min T}v_{T-\min T}\). Clear denominators once per terminal row with \(D=\operatorname{lcm}(1,\ldots,b)\).

Since the elimination uses pivots 1, the compact integer determinant equals \(\pm D^{\binom{m-1}{k-1}} E_k(\lambda)\). In particular all the \(p\)-adic valuation assertions are preserved for \(p>b\), not just mod-\(p\) vanishing. The replay compares dense and compact determinants exactly for every nonsaturated calculation through Band 10, with both known powers of \(D\) accounted for. For example the Band-14 order-3 union uses a 792-dimensional compact determinant rather than a 1716-dimensional dense compound.

When the union compound is larger, one can instead use the derivative of the first determinant at its target. A nullity of at least two implies that after an invertible **constant** row reduction modulo \(p\), at least two polynomial rows vanish at \(\lambda=1\). Each is divisible by \(\lambda-1\), so the determinant and its derivative both vanish at that point. The compact reduction uses pivots 1 even as a polynomial operation in \(\lambda\), so the derivative test applies to it directly. The integer derivative is evaluated by the exact identity
\[
 (\det M)'=\det M\ \operatorname{tr}\!\left(M^{-1}M'\right)
\]
at the target where \(M\) is nonsingular over \(\mathbb Q\). The code solves the rational matrix equation, not a finite difference or a numerical derivative. For example in Band 15, order 3, the derivative cut only needs 78 rows, compared with 1,287 for the compact union determinant. One independent union replay at the same band agreed.

## Independent exponent cutoff

For an actual split candidate \(q^2\mid\Phi_f(p)\), not just \(q^2\mid p^f-1\). Indeed modulo \(q\) the order is exactly \(f\), so none of the proper cyclotomic factors indexed by divisors of \(f\) is divisible by \(q\). For \(p\ge3\), the cyclotomic Möbius formula gives
\[
 \Phi_f(p)
 \le p^{\varphi(f)}\prod_{j\mid f,\ \mu(f/j)=-1}(1-p^{-j})^{-1}
 <2p^{\varphi(f)}.
\]
For the strict inequality use the finite product bound \(\prod(1-p^{-j})\ge1-\sum p^{-j}>1/2\). Because \(2p^e\le bp^e\le q^2\), one concludes \(e<\varphi(f)\). In particular every order-three below-degree split collision must be in \(e=1\), so \(p>q\); higher exponents do not have to be searched for at all. The inequality in this deduction is kernel-checked conditional on the height estimate; the Möbius estimate itself is prose here.

## Reproducible checks and boundary

The exact checks certify that **Bands 7 through 16 have no below-degree odd/odd collision at any prime-square degree**. Combined with the capacity exclusion of Bands 1–6, this forces \(p<q^2/17\) for a common odd-valuation prime \(p\le q^2\). Equality would force \(q=p=17\), a prime already excluded. The omitted prime \(p=q\) has leading digit 1 and gives no conductor valuation (the normalized reduction is a monomial). This is a pointwise exclusion over the entire prime-square family, including strict Q3, not a finite-degree scan.

The exact replay checks the full indicated small-band range over **all** allowable probes and roots, not only bounded \(q\). It takes the gcd of the two compact determinant cuts, removes all primes at most \(b\), tests \(p^2\) in the first cut when a prime remains, and verifies the remaining modular polynomial factors using reconstruction and finite-field irreducibility criteria. The exact primes retained by a determinant relaxation are not automatically active. In particular Band 8, \(p=13\) survives both simple divisibilities but not the double-divisibility test. In Band 16 the order-3 derivative cut retains \(17^6\), the order-5 joint cut retains \(17^{21}\), and the order-7 linear complement retains \(17\cdot421\cdot12148035741946829\). These are all excluded by the exact norm-one factor test. The last large prime is certified by recursively checking a Lucas certificate for its complete \(p-1\) factorization, rather than trusting a probable-prime flag. Use --bmin 16 --bmax 16 --only-order 7 to replay this fast final row separately.

A strict-Q3 arithmetic split control is \(q=1291\), \(n=1666681\), \(p=135119\), \(b=12\), \(e=1\), \(f=5\). It passes both the prior capacity and Wieferich splitting tests (\(p^5\equiv1\bmod q^2\), \(p\not\equiv1\bmod q\)), but is excluded by the joint certificate. Exact direct modular powering and gcd with \(X^q-1\) and \(X^{q^2}-1\) independently find no root. This is not a full discriminant calculation at that degree.

Lean checks the orbit norm-one identity, strict capacity and linear-complement core, lifted determinant-row divisibility over the integers and the derivative obstruction over a polynomial ring, conditional exponent inequality, and the split-control arithmetic. The companion/exterior eigenvalue proof, compact reduction, and finite band exhaustion are mathematical prose and exact executable evidence, not Lean declarations.

Replay:

    python3 Yamamura/Research/check_split_norm_one_bands.py --bmax 16
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Verification: Lean 4.36.0 via Elan, 4,200 build jobs, two kernel replays, eight harness tests; ten direct and 3,302 transitive imports. Representative replay through Band 12: 1.139 seconds wall, 62,024 KiB peak child RSS, Python 3.12.16 / python-flint 0.9.0 / SymPy 1.14.0.

The remaining obligation is a positive degree-adaptive witness, or a no-cancellation theorem for the unbounded digits and the above-degree split sector.

## Lean verification status

`Yamamura.Research.SplitNormOneBands` compiles under Lean 4.36 and is kernel-checked: the geometric norm-one orbit identity, strict capacity of norm-one pairs, row divisibility, the polynomial derivative mechanism, and the conditional exponent inequality. Registered as graph node `split-norm-one-bands-input`. The compound eigenvalue bridge, height bound, full band exhaustion, and the above-degree split sector remain unformalized.
