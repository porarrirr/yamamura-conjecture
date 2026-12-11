# Geometric cofactor jets and small-complement cuts below a prime-square degree

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7584089705)), #253, #441, #551, #556, #560, #564. Target/exploration; no changes to the fixed target, result, proof graph, workflow or verifier. The norm-one condition, strict capacity, exterior-eigenvalue conditions and compact row-chain reduction are from #560. The new steps are the nonstationary geometric cofactor reconstruction, a centered quadratic trace condition, and a power-series evaluation of the compound cuts which does not build exterior matrices or factor the large trace resultant.

## 1. Exact cofactor reconstruction from the geometric differential equation

Let \(p\) be prime, \(1\le b<p\), \(H_b=\sum_{j=1}^{b}X^j/j\), \(K_b=H_b/X\) and \(S_b=1+X+\cdots+X^{b-1}\). Let \(G\) be a nonconstant squarefree monic polynomial over \(\mathbb F_p\), coprime to \(X(X-1)\), of degree \(k\). A proposed set of support orbits is the statement \(K_b=GV\), where \(\deg V=\delta=b-1-k\).

The derivative \(H'_b=S_b\) has no harmonic coefficients. At the roots of \(G\), the first two derivatives force, with \(y\) the class of \(X\) modulo \(G\),
\[
 V_0=\frac{S_b(y)}{yG'(y)},\qquad
 V'(y)=\frac{S'_b(y)/2-(G'(y)+yG''(y)/2)V_0}{yG'(y)}.
\]
Use \(S_b(y)=(y^b-1)/(y-1)\) and \(S'_b(y)=(by^{b-1}-S_b(y))/(y-1)\), computing only modular powers and inverses. If \(V_0\) is the canonical remainder mod \(G\), the second digit is \((V'(y)-V_0'(y))/G'(y)\). When \(p=2\) the recursion below simply stops before a nonunit denominator; all actual applications are odd \(p\).

**Any-depth version.** In \(A=\mathbb F_p[Y]/G\), substitute \(X=y+u\). For \(h<p\), the derivative and the vanishing value of \(H_b\) force
\[
 [u^i]\frac{H_b(y+u)}{u}=\frac{[u^i]S_b(y+u)}{i+1},
 \qquad 0\le i<h .
\]
The right-hand side comes from the truncated binomial ratio \(((y+u)^b-1)/(y+u-1)\). The series \(\big((y+u)G(y+u)\big)/u\) has unit constant \(yG'(y)\). Divide by it and recover \(V_h\) of degree \(<hk\) using the isomorphism
\[
 \mathbb F_p[X]/G^h\cong A[u]/u^h.
\]
Indeed \(G(y+u)/u\) is a unit; recursively the coefficient of \(u^i\) of the \(G\)-adic digit \(G^iW_i\) is \(G'(y)^iW_i(y)\), uniquely invertible in \(A\). This proof also allows reducible squarefree \(G\).

If \(\delta<hk\), actual support implies \(V_h=V\), so a degree larger than \(\delta\), a wrong constant term \(G(0)V_h(0)\ne1\), or a wrong leading coefficient of \(V_h\) disproves the candidate. A concrete false positive even when the degree and both endpoint coefficients match is recorded in the [one-jet failure note](../failures/split-one-jet-endpoints-are-not-support.md). The degree inequality alone is only a **necessary** condition in general. There is also a precise full-depth converse: if \(hk>b-1\), and \(\deg V_h\le\delta\), then the constructed \((XGV_h)'\) is congruent to \(S_b\) modulo \(G^h\) by the construction. The polynomial difference has degree \(\le b-1\), so is zero. Both antiderivatives vanish at zero and have degrees \(\le b<p\), hence are equal. In this range the test is exact, not merely a filter.

For a relative-split below-degree odd/odd collision at \(n=q^2\), \(p<q^2\), use the \(b\) from the leading digit. In #560's notation \(f=\operatorname{ord}_q(p)=\operatorname{ord}_{q^2}(p)\) is odd, and each actual orbit has degree \(f\) and norm one. Select their disjoint product for \(G\), with \(k=2f\) and \(G(0)=1\). An individual upper factor can likewise be rejected before any pair test. This is the **nonstationary** leading-digit case: \(S_b\) does not vanish at these roots since their order is at least \(q>b\). It differs from the multiplicity-\(J+1\) cofactor criterion for \(p>n\) in #564.

Two strict Q3 controls, both beyond the Band-16 cutoff:

* At \(q=331,p=4483,b=24,f=11\), the upper-conductor candidate degree bound is 12. The first jet always passes (degree at most 10), but the second jet has degree 20 or 21 for **all 9,930** upper orbit factors, excluding upper support outright.
* At \(q=457,p=2069,b=100,f=19\), the paired candidate degree bound is 61. The first jet always passes (degree at most 37), but the second jet has degree 74 or 75 for **all 263,232** pairs of the 24 lower and 10,968 upper orbit factors. This excludes the pair independently of harmonic-coefficient construction.

At each control the exact roots are generated from a primitive \(q^2\)-th root in the appropriate finite field, all exponent orbits are counted exactly, and ordinary harmonic gcds with the two cyclotomic orders are units as independent checks. These below-degree controls alone do not imply nonsquareness.

An independent **actual above-degree witness** at the first anchor \(331^2=109561\) uses \(p=275393\). This prime is 1 modulo 331 but not modulo \(331^2\). Among the 330 nonidentity 331st roots the unique zero of the actual \(F_n\) is 19739; its lift modulo \(p^2\) is 67834548106, and the lifted value is 42905954007 (a nonzero multiple of \(p\)). At a primitive \(331^2\)-th root the relative power basis has length 331 by its residue order. The shortened constant-coordinate polynomial \(331+H_{331}\) is coprime to \(\Phi_{331}\) mod \(p\), so the upper conductor is a unit. Therefore the full rational discriminant has \(v_{275393}=1\); the scaling factors are all units at this prime. This is not a first-coverage claim. The exact arithmetic is independent of the below-degree jet test.

## 2. Uniform linear-complement arithmetic

For a same-degree norm-one pair, the monic version \(P_b=bK_b\) has a monic complementary factor of degree \(s=b-1-2f\) and constant \(b\). At the minimum \(s=1\), we must have \(X+b\) as a factor, as in #560. Put \(D=\operatorname{lcm}(1,\ldots,b)\), \(N=|D K_b(-b)|/\gcd(D, D K_b(-b))\). Thus every possible \(p>b\) divides \(N\). For each such prime, form \(W=P_b/(X+b)\) over \(\mathbb F_p\); it would be the proposed union of two degree-\(f\) factors, so it must divide \(X^{p^f}-X\). This test needs only Frobenius powering, not a full factorization of \(W\) or of \(p^f-1\).

Complete integer factorizations (reconstructed and certified by FLINT integer primality) followed by exact Frobenius remainders exclude **all prime-square roots \(q\)** for the following **specified** \((b,f)\) cases: \((20,9),(24,11),(28,13),(32,15),(36,17),(40,19),(52,25),(60,29)\). The 32 checked primes are all prime divisors greater than \(b\) of the corresponding numerators, not a bounded sample. This does not exclude other orders in those bands.

## 3. Quadratic complements: a centered trace obstruction

When \(s=2\), the complementary factor has the form \(X^2-zX+b\) for \(z\in\mathbb F_p\). Here \(b=2f+3\); write \(d=b-1=2w\) and \(A_b=D K_b\). Produce two integer polynomials \(E(Z),O(Z)\) from the normal form of \(b^w X^{-w} A_b\) in \(X^2-ZX+b\). If \(X^j=E_j+XO_j\), their recurrence is \((E_{j+1},O_{j+1})=(-bO_j,E_j+ZO_j)\). Negative exponents use the other root \(Z-X\), giving \(X^{-j}=b^{-j}(E_j+ZO_j-XO_j)\). Thus \(\deg E\le w\), \(\deg O<w\), and all denominators clear by \(b^w\). If the complementary factor exists, setting \(Z=z\) gives \(E(z)=O(z)=0\).

The integer trace resultant \(T=\operatorname{Res}(E,O)\) is nonzero. Indeed a common complex trace would give a quadratic factor of \(A_b\) with root product \(b\); this is impossible because the full root product has modulus \(b\), and **every** root has modulus strictly greater than 1 (the coefficient-difference argument of #560). Thus any such collision prime divides an explicit nonzero trace integer computed at half degree, with no orbit choices and no assumptions on irreducibility of the complement. At strict Q3 \(q=5107,p=528811,b=49,f=23\), it rejects the putative quadratic complement directly: \(T\equiv448345\not\equiv0\bmod p\).

## 4. Exterior product cut without exterior matrices or large factorization

Take a positive integer working modulus \(M\) coprime to \(1,\ldots,\max(b,N)\), \(N=\binom{b-1}{f}\). Let \(\alpha_i\) be the formal roots of the monic \(P_b\); all computations can be justified after reduction at each prime of \(M\), or via symmetric polynomial identities over the rational coefficient ring localized at the unit indices. Define
\[
 B(t)=t^{b-1}P_b(1/t),\qquad
 C(t)=\prod_{|I|=f}(1-t\prod_{i\in I}\alpha_i).
\]
The power sums \(s_j=\sum\alpha_i^j\) come from \(-B'/B\). For each \(j\), the power sum of the exterior eigenvalues is
\(c_j=e_f(\alpha_1^j,\ldots,\alpha_{b-1}^j)\); compute it by the degree-\(f\) Newton recurrence from \(s_j,s_{2j},\ldots,s_{fj}\). Then
\[
 C(t)=\exp\left(-\sum_{j=1}^N c_j t^j/j\right)\pmod {t^{N+1}}.
\]
Only inverse, derivative, integral and multiplication of truncated power series are used; Newton doubling of the exponential needs only the stated index units. The checker verifies the resulting logarithmic derivative equation. In particular \(C(1)\) is the norm-one compound determinant up to sign, without constructing an \(N\times N\) matrix. A genuine pair must make it zero mod \(p\).

For a quadratic complement use \(M\) equal to the part of the trace resultant supported at primes greater than \(N\). Check all removed primes \(b<p\le N\) independently for two degree-\(f\), constant-minus-one factors. A unit gcd \(\gcd(C(1),M)=1\) excludes every prime divisor of the retained trace integer **without factoring it**. The exact checks at \((b,f)=(17,7),(21,9)\) give gcd 1; the respective retained moduli have 648 and 1008 bits and the corresponding exterior degrees are 11,440 and 167,960.

For the ordinary value/derivative cut, the compact integer determinant of #560 equals \(\pm D^c\lambda^N C(\lambda^{-1})\), with \(c=\binom{b-2}{f-1}\) and one constant sign. Row \(\ell_1\) bounds on that matrix at \(\lambda=1\) bound the exact absolute value of its determinant. Applying the same bounds with one row replaced by its derivative and summing bounds its determinant derivative. Choose a prime-power modulus \(M\) of a prime \(>N,b\), larger than twice both bounds. Then \(D^c C(1)\) and \(D^c(N C(1)-C'(1))\) give the two exact integers up to common sign by centered modular reconstruction. The ordinary double-nullity test says any genuine pair has \(p\) dividing both these integers. If their gcd is \(b\)-smooth, the corresponding whole sector is impossible. This is an exact alternative to rational matrix solves, not an assumed distribution of primes.

**Complete Band 17.** Orders 3 and 5 in Band 17 have exact compact determinant/derivative gcds supported on primes at most 17. The exact integer reconstruction uses pairwise coprime prime-power chunks, each with prime larger than the exterior dimension, until the product exceeds twice the absolute bound. The order-3 and order-5 exterior dimensions are 560 and 4,368 (compact dimensions 105 and 1,365). The order-5 two integer values have bit lengths 37,721 and 37,720, reconstructed from 52 chunks; this avoids the monolithic rational solve. Order 7 is excluded by the quadratic trace and modular exterior cut above. These are the only possible odd orders, so **Band 17 is completely excluded** over all prime-square degrees. In conjunction with #560 this improves the prior cutoff to \(p<q^2/18\) for a below-degree common odd-valuation prime. We do not assert a complete Band 21 cut: its verified statement is only order 9.

## Replay and limits

```sh
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 Yamamura/Research/check_split_geometric_cofactor.py --pairs
python3 Yamamura/Research/check_split_small_complements.py --big-quadratic --band17-all
lake exe cache get
lake env lean Yamamura/Research/SplitGeometricCofactor.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

Lean 4.36.0 ordinary verifier PASS (4,196 jobs, two kernel replays and eight tests; five direct and 3,082 transitive imports). The local jet checker uses 270 independent modular differential-equation controls and 90 genuinely supported packages, with exact degree-overshoot checks, in addition to the two strict-Q3 orbit enumerations. The small-complement checker includes 72 independent centered-polynomial divisions and comparison to exact dense exterior determinants in small degrees. Lean checks the actual harmonic derivative, both cofactor jets, monic remainder logic and the exact differential converse inputs, formal-exponential prefix uniqueness over a commutative ring, and the reciprocal trace recurrence. The full analytic and computational cuts are the paper proof plus exact arithmetic, not a linked target. Measured Python/FLINT replays: 49.74 s and 71,724 KiB for the two inclusive jet enumerations; 45.31 s and 96,072 KiB for the compact CRT order-3 and order-5 pair. The optional order-9 quadratic component took about 95 s in its direct benchmark.

These certificates do not force an odd valuation at an arbitrary degree. They leave most unbounded leading digits and the fully split above-degree crossing problem untouched.

## Lean verification status

`Yamamura.Research.SplitGeometricCofactor` compiles under Lean 4.36 and is kernel-checked: the true harmonic derivative, cofactor reconstruction formulas, the differential converse inputs, formal-exponential prefix uniqueness, and quadratic trace reduction. Registered as graph node `split-geometric-cofactor-input`. The field-level collision applications, CRT reconstruction, and unbounded bands remain unformalized.
