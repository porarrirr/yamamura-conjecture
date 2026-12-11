# Joint deep-valuation bounds for tame harmonic branches

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7619327131)), #642/#643/#645. Those PRs give scalar and particular quadratic digit maps. Here the bound depends on the **sum** of residue degrees of distinct marked factors and holds for any such selection in any band. It is not a bound on the proportion with square discriminant.

## Exact collision bound

Fix an odd prime \(p\), and a monic polynomial \(P\) of degree \(1\le d\le p-2\) over \(\mathbb F_p\) with \(P(0)\ne0\). In \(A=\mathbb F_p[X]/P\), write \(x=[X]\) and \(h_r=\sum_{i=1}^r x^i/i\), \(0\le r\le p-1\). No irreducibility is required. At a gap \(L\), allowed starts satisfy \(0\le r\le p-1-L\). Since \(x\) is a unit, a collision is equivalent to
\[
 P\mid \sum_{i=1}^L X^{i-1}/(r+i).
\]
The polynomial on the right has degree \(L-1\), so \(L\le d\) is impossible. Otherwise clear denominators and form
\[
 M(T)=\sum_{i=1}^L x^{i-1}\prod_{1\le j\le L,\ j\ne i}(T+j)\in A[T].
\]
Its \(d\) coordinate polynomials in the power basis are linearly independent: evaluating at \(T=-i\) gives a nonzero multiple of \(x^{i-1}\), and the first \(d\) values span \(A\). If there are \(c\) collision starts, their \(c\) linear factors divide every coordinate. The space of degree-at-most-\(L-1\) polynomials divisible by their product has dimension \(L-c\). Thus the number of pairs at gap \(L\) is at most \(\max(0,\min(p-L,L-d))\).

For the shortest possible gap \(d+1\), the penultimate coefficient of the monic polynomial must be \((r+d+1)/(r+d)\). This permits at most one such pair over **all** fibres, and none when the coefficient is 1. The other coefficients must still match. Consequently each fibre has size at most \(B=\lfloor p/(d+2)\rfloor+1\): all consecutive gaps are at least \(d+2\) except possibly one saving a unit of diameter. If the test at gap \(d+1\) fails use \(\lfloor(p-1)/(d+2)\rfloor+1\).

## Transfer to actual joint valuations

Let \(bp^e\le n<(b+1)p^e\), \(1\le b<p\), \(p\nmid n\). Let \(P\) be the product of any selected **distinct** irreducible factors of \(\sum_{i=1}^b X^{i-1}/i\bmod p\) whose roots are nonidentity \(n\)-th roots. Apply inverse \(e\)-fold unramified Frobenius separately to \(p^e F_n(\zeta)\) for one Teichmüller root \(\zeta\) in each factor. This preserves norms and valuations. For \(D_k=\lfloor n/p^{e-k+1}\rfloor\) at precision \(k\le e\), the stratum of denominator valuation \(e-t\) contributes
\[
 p^t\!\!\sum_{1\le j\le\lfloor D_k/p^{k-1-t}\rfloor,\ p\nmid j}
                  (\sigma^{-t}\zeta)^j/j,\qquad 0\le t<k.
\]
Thus the twisted vector depends only on \(D_k\). If \(k+1\le e\), moving from child \(pD_k\) to \(pD_k+r\) changes only the newest stratum; its increment divided by \(p^k\) and reduced mod \(p\) is \(y^{pD_k}h_r(y)\) with \(y=\sigma^{-k}\bar\zeta\). Frobenius preserves each chosen factor, so CRT identifies the residue tuple \(y\) with \(x\) in \(A\). The prefactor is a unit. At most \(B^{k-1}\) of the \(p^{k-1}\) leading cells keep **all** chosen valuations at least \(k\).

For squares \(n=s^2\), each cell has degree width \(p^{e+1-k}\). Taking square roots of the endpoints bounds its population by \(1+p^{e/2+1-k}/(2\sqrt b)\), even without the odd-root or Q3 conditions. Therefore the number satisfying the simultaneous depth condition is at most
\[
 B^{k-1}\left(1+\frac{p^{e/2+1-k}}{2\sqrt b}\right).
\]
At \(k=\lfloor e/2\rfloor+1\), this is \(O_{p,b}(B^{e/2})\), exponentially smaller than the unrestricted harmonic-band population \(\asymp_{p,b}p^{e/2}\). This is not a relative bound against the possibly smaller Q3/torsion intersection and does not exclude shallow angular cancellation or one especially deep orbit.

## Two actual simultaneous depth-two examples

A scan of primes \(5\le p<500\), bands \(3\le b\le24\) (extended to \(b\le99\) for \(p\le197\), always \(b<p\)), and distinct odd-order factors of degree at most three tests 593 pairs. Two joint second-digit zeros yield the following actual strict-Q3 anchors. Re-evaluating the original normalized polynomial by denominator strata gives active valuations \(1,1,2,2\) in both cases.

| \(p\) | \(b\) | \(s\) | \(e\) | factors at depth 2 | normalized valuation | normalized resultant unit | class |
|---:|---:|---:|---:|---|---:|---:|---|
| 47 | 29 | 82363 | 5 | \(X+5,\ X+35\) | 6 | 31 | nonsquare |
| 83 | 82 | 5202039 | 6 | \(X+52,\ X+74\) | 6 | 31 | square |

The whole-class calculation includes all factors, not just those in the search. Let \(P_0\) be the product of all marked factors and \(T=S_n/P_0\bmod p\), \(D=\deg T\). Let \(Q=b\sum_{j=1}^b X^{j-1}/j\) be monic. The complementary resultant is
\[
 (-1)^{Db} b^{-D} P_0(0)^{-1}
 \prod_{I^m\parallel Q} N_{\mathbb F_p[X]/I\,/\,\mathbb F_p}(T\bmod I)^m .
\]
Indeed \(p^e F_n\bmod p=(XQ/b)^{p^e}\), \(T(0)=P_0(0)^{-1}\), and raising a base-field scalar to \(p^e\) is the identity. At a marked root \(\alpha\), use \(T(\alpha)=n\alpha^{n-1}/((\alpha-1)P_0'(\alpha))\); at other roots use the ordinary quotient, taking \(S_n(1)=n\). Multiply by the normalized angular norms from the marked evaluations. Since \(F_n'=S_n\), the discriminant differs from this complete normalized resultant by the usual sign, the leading-coefficient factor \(n\), and the inverse scaling \(p^{-e(n-1)}\). The sign is positive and the factors are squares for odd-square \(n\). The opposite angular signs above therefore apply to the actual discriminant.

Both behaviors persist on infinite odd-root sequences and infinitely many strict-Q3 returns. Fix \(L\) equal to the lcm of \(p^f-1\) for all harmonic residue degrees \(f\). Let \(a\) increase through positive multiples of \(\operatorname{ord}_L(p)\) and use \(s_a=s p^a+2L\). This preserves oddness, tameness and the class of \(s\bmod L\), hence all marked orbits. The regular complement squareclass is also unchanged: the exponents in nonidentity torsion evaluations are preserved, while the varying scalar \(n\) is a square unit. The normalized band coordinate \(s_a^2/p^{e+2a}\) tends to \(s^2/p^e\), strictly interior to its third-precision cell since \(s\) is prime to \(p\) and \(e>2\). Thus the stable jets preserve the angular results. Irrational rotation by \(2\operatorname{ord}_L(p)\log_2 p\) gives infinitely many strict-Q3 returns. This is not a pointwise selector: the prime-83 progression is a genuine local failure.

## Checks and next goal

The exact Python checker enumerates 4,434 collisions in 816 individual or paired algebras, re-evaluates the two new Q3 anchors independently of the stable formula, and replays three established Band-3 cases. Lean checks the degree obstruction, uniqueness of the penultimate ratio, packing inequality and numerical signs; vector rank and field linkage are written proofs. Replay:

    python3 Yamamura/Research/check_joint_harmonic_prefix.py
    python3 scripts/verify.py

Next: turn the orbit resolution data into a sign surviving all factors, or select a regular witness at every prescribed prime-square degree. These results alone do neither.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.JointHarmonicPrefix` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.JointHarmonicPrefix` compiles under Lean 4.36 and is kernel-checked: the divisibility degree obstruction `gapTooShort`, penultimate ratio injectivity, the packed-fibre saving bound (at most one consecutive gap can save diameter) and anchor signs at 47/83. Registered as graph node `joint-harmonic-prefix-input`. The joint harmonic prefix bound in full generality remains unformalized.
