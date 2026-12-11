# Prime-power Frobenius dichotomy and the split small-band theorem

Refs #1, #603, #605, #636 and #643. The previous below-root nonvanishing results motivate a different cut that applies also above the root \(q\). Read the [published resultant reduction](https://math.colgate.edu/~integers/z39/z39.pdf), §1, for the connection to the whole discriminant.

## All-depth dichotomy

Let \(p,q\) be distinct primes with \(q\) odd. Suppose a root \(\alpha\in\overline{\mathbb F}_p\) has exact order \(q^j\), \(j>0\), and residue degree \(f>1\). Then exactly one of the following cases applies:

* If \(q\nmid p-1\), its absolute norm is 1, since it has \(q\)-power order but lies in \(\mathbb F_p^\times\). For a proper subfield \(\mathbb F_{p^{f/\ell}}\), the relative norm is 1 whenever \(q\nmid p^{f/\ell}-1\), by the same order argument.
* If \(q\mid p-1\), let \(a=v_q(p-1)\). The elementary lifting exponent formula gives \(f=q^{j-a}\) (because \(f>1\), necessarily \(j>a\)). Thus \(\alpha^f\) has order \(q^a\) in \(\mathbb F_p\), and the minimal polynomial is exactly \(X^f-\alpha^f\), by equality of degrees.

For \(n=q^2\) all nonsplit singular roots are in the first case. To see this, the binomial branch would have \(j=2,\ a=1,\ f=q\), and \(p>q\). In any genuine leading band \(b\), with \(b\,p^e\le q^2\) and \(e\ge1\), one has \(b<q\), too small to contain the degree-\(q\) factor of \(Q_b=H_b/X\), where \(H_b=X+X^2/2+\cdots+X^b/b\).

For order $q$ the residue degree is exactly its order modulo $q$. For the relative norm in the first case there are two possibilities at order \(q^2\). If \(f=\operatorname{ord}_q(p)\), then \(q\nmid p^{f/\ell}-1\) for all \(\ell\mid f\). If \(f=q\operatorname{ord}_q(p)\), one can have \(q\mid p^{f/q}-1\), and the relative norm to that subfield need *not* be 1 (indeed it can have order \(q\)). We therefore only use \(\ell\) dividing \(\operatorname{ord}_q(p)\). In the finite range \(b\le9\), the only possibility for \(f=q\operatorname{ord}_q(p)\le b-1\) and \(\operatorname{ord}_q(p)>1\) is \(q=3,f=6\); here \(\ell=2\) gives the required cut and equals the smallest prime divisor of \(f\). For even \(f\) in the entire proof, take \(\ell=2\) directly: since \(q\) is odd, \(p^{f/2}\) has order 2 modulo \(q^j\), hence is \(-1\), and the orbit has an actual inverse pair.

## Exact finite theorem at every local prime

**For every odd prime \(q\), every \(p\neq q\) in Bands 1–9 of degree \(q^2\), all singular roots of the full normalized discriminant are linear over \(\mathbb F_p\). In Bands 10–14 there is no even-degree singular factor.**

In Bands 1–2 this is trivial degree bounds. In Bands 3–9, for a nonlinear root, use the preceding relative cut with \(\ell\) the smallest prime factor of its residue degree \(f\). Indeed, if \(f\) has no extra factor \(q\) use any \(\ell\), and the sole exceptional small-degree pattern \(f=6\) was handled by the inverse cut. A full relative orbit supplies \(\ell\) distinct roots of the harmonic polynomial with product 1. For \(Q_b\) cleared of denominators as \(\sum a_iX^i\), let \(A\) be its leading coefficient and let \(C\) be the integer companion of the monic polynomial with roots \(A\alpha_i\). Then \(p\) divides
\[
 \det(\mathop{\bigwedge}^\ell C-A^\ell I).
\]
Here \(p>b\), the leading digit condition, so \(A\) is invertible at \(p\). Even if the harmonic polynomial has repeated reduction roots, the distinct relative orbit gives distinct eigenvalue slots and the determinant still vanishes. The replay independently reconstructs each signed characteristic evaluation via Newton identities on the root power sums and via exterior minors, completely factors the integer determinants, verifies modular factorization by Rabin tests, and computes exact multiplicative orders. It keeps only norm-one factors, which is necessary for all nonlinear prime-square roots. The only odd prime-power orders among the resulting 13 rows are:

| required band | local \(p\) | residue degree | order | root prime \(q\) | actual band at \(q^2\) |
|---:|---:|---:|---:|---:|---:|
| 5 | 11 | 2 | 3 | 3 | \(p>q^2\) |
| 6 | 19 | 2 | 5 | 5 | 1 |
| 7 | 17 | 2 | 9 | 3 | \(p>q^2\) |
| 7 | 43 | 5 | 3500201 | 3500201 | 1 |

In Bands 10–14 the same method for even factors uses the smaller reciprocal resultant \(\operatorname{Res}(Q_b,X^{b-1}Q_b(1/X))\) and tests the relative exponent \(p^{f/2}+1\). This gives six exact reciprocal-order rows; the only odd prime-power candidate again has \(p>q^2\). These conclusions concern the singular factors, not the absence of split singularity (for example, \(n=83^2,p=2657\) has a split singularity).

## The distinction from higher prime powers is genuine

At \(n=3^{54}=58149737003040059690390169\), one has strict Q3 with \(K=85\) and \(p=11,e=24,b=5\). Modulo 11 the harmonic factor after clearing denominators is
\[
 (X+7)^2(X^2+X+1).
\]
The root \(4\) of the repeated factor has order \(5\), so the only active roots are the two primitive cubes. At a lifted \(\zeta\) of order 3, the normalized \(G=11^{24}F_n\) equals \(44+66\zeta\bmod 121\). Its norm has valuation 2 and unit \(4^2-4\cdot6+6^2=6\bmod 11\), a nonsquare. The complement is a square unit: the monomial product is 1, the inactive factor occurs twice, the leading coefficient is raised to even degree, and the active complementary derivative ratio is \(n^2/(3\cdot 3)\) from the two values of \(S_n'/\Phi_3'\). Hence the **whole** discriminant is nonsquare over \(\mathbb Q_{11}\) at this strict-Q3 anchor, despite even valuation. This is a genuine nonsplit higher-prime-power case and an explicit limit to extending the split theorem from \(q^2\) to all \(q^{2a}\).

## Verification boundary

Run the Python/FLINT replay, Lean module and ordinary project verifier. Lean covers the dimensional obstruction, candidate band exclusions, and exact anchor arithmetic; the field, resultant and norm linkage is the written proof. This does not construct a nonsquare prime for an arbitrary prescribed \(q^2\); the next step is uniform control of the split contributions or of the regular-unit signs.



Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PrimePowerTorsionDichotomy` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.PrimePowerTorsionDichotomy` compiles under Lean 4.36 and is kernel-checked: the general binomial band-exclusion theorem `cannotFitBinomial`, alignment certificates for the four odd prime-power torsion candidates, the strict-Q3 Band-5 higher anchor range, and the unshifted angular norm sign. Registered as graph node `prime-power-torsion-dichotomy-input`. The full prime-power harmonic torsion dichotomy remains unformalized.
