# Relative torsion norm cuts for primes below the square root

Refs #1, #603, #605. This extends #605's absolute compound cutoff and exact Bands 1–7. No target or active-route change.

Let \(q\) be an odd prime, \(n=q^2\), and \(b=\lfloor n/p^e\rfloor\) be the actual leading digit at a prime \(b<p<q\). Put
\[
Q_b(X)=b\sum_{i=1}^b X^{i-1}/i,\quad d=b-1,\quad D=\operatorname{lcm}(1,\ldots,b).
\]
A singular normalized discriminant mod \(p\) means \(Q_b\) has a common root \(\alpha\) with \((X^{q^2}-1)/(X-1)\), by the same actual derivative/resultant identity as #605. In particular \(\alpha\) has order \(q^a\), \(a=1\) or 2, and Frobenius degree \(f\le d\). Degree 1 or 2 is impossible, since \(p,q\) are odd when \(p>b\ge2\), so \(p+1<q\); the case \(p=2\) for a nonconstant \(Q_b\) cannot arise with \(b<p\).

## Relative cut, including a growing-band quantitative improvement

Write \(f=\operatorname{ord}_{q^a}(p)\). Since \(f<p<q\), the order is also \(f\) modulo \(q\): the kernel of reduction from modulus \(q^a\) to modulus \(q\) has \(q\)-power order. Consequently \(q^a\mid\Phi_f(p)\), by factoring \(p^f-1\), since no proper divisor of \(f\) contributes a \(q\)-factor. For every prime \(\ell\mid f\), \(q\) does not divide \(p^{f/\ell}-1\). Cancel this factor from \(p^f-1\) to obtain
\[
 \prod_{i=0}^{\ell-1}\alpha^{p^{i f/\ell}}=1.
\]
These \(\ell\) factors are distinct. The stronger necessary condition is that \(p\) divide the numerator of **each** appropriate compound value \(C_\ell=\prod_{|I|=\ell}(1-\prod_{j\in I}\alpha_j)\), with \(\alpha_j\) now the complex roots of \(Q_b\). This replaces the old single compound at size \(f\). For any \(\ell\) the complex-root product represents a symmetric rational polynomial, so its reduction at \(p>b\) is compatible; a Frobenius orbit of \(\ell\) distinct roots is a valid subset even if other factors have multiplicity.

The complex roots satisfy \(1<|\alpha_j|\le2\). In fact multiplying the decreasing-positive-coefficient polynomial by \(1-X\) excludes all roots in the unit disk by the triangle inequality; equality on the circle forces \(X=1\), which is not a root. The same triangle bound inside the disk, for the nonincreasing coefficients of \(X^dQ_b(2/X)\), gives the upper bound. Thus \(C_\ell\ne0\). Scaling roots by \(D\) gives a monic integer polynomial; therefore \(D^{\ell\binom d\ell}C_\ell\) is a nonzero integer of absolute value at most \((3D)^{\ell\binom d\ell}\). Every applicable \(\ell\) gives that effective cutoff.

In particular:

- If \(f\) is even, the relative packet is \(\alpha,\alpha^{-1}\). With \(H=DQ_b/b\in\mathbb Z[X]\) and \(H^*=X^dH(1/X)\), \(p\mid\operatorname{Res}(H,H^*)\). The resultant is nonzero by the complex-root bound. Sylvester–Hadamard bounds it by \((D\sqrt b)^{2d}\), which excludes every even orbit once \(p\) exceeds this explicit bound. In fact \(\log D\le (2b+O(\log b))\log 2\): writing \(L(t)=\operatorname{lcm}(1,\ldots,t)\), the quotient \(L(t)/L(\lceil t/2\rceil)\) divides \(\binom t{\lfloor t/2\rfloor}\). Each newly entering prime power contributes at least one factor of its prime to the binomial by the factorial valuation formula, with at most one new power per prime. Iterate the upper bound \(2^t\) for this binomial. Therefore the even-orbit exclusion holds for \(b\le c\sqrt{\log p}\) with any fixed \(0<c<1/\sqrt{4\log 2}\) and sufficiently large \(p\).
- For composite \(f\), choosing its smallest prime divisor gives \(\ell\le\sqrt d\). The log of the bound is at most \(\sqrt b\, b^{\sqrt b}\log(3D)\). For \(b\le c(\log\log p/\log\log\log p)^2\), any fixed \(0<c<1/4\), this is less than \(\log p\) for sufficiently large \(p\): take logs again and the leading term is at most \((2\sqrt c+o(1))\log\log p\). Thus at those growing bands only **prime** Frobenius degrees can remain singular. Large prime-degree orbits are not excluded by this improvement.

## Exact extension and replay

The script computes all relevant compound numerators in Bands 8–9 with both the Newton recursion (adapted from #605) and integer exterior determinants. At \(\ell=2\) there is a cheaper independent square formula: \(\operatorname{Res}(H,H^*)=a^{2d}\prod_i(1-\alpha_i^2)\, C_2^2\), where \(a\) is the leading coefficient of \(H\). At Bands 10–14 only the even-degree sector is checked. The checker verifies integer factor products and proves those factors prime with FLINT; residue factors are checked by reconstruction and Rabin's criterion. Of 47 relevant rational band/cut candidates and 18 matching-degree factors, only three pass the \(\Phi_f(p)\) test. At \(p=1666211\) no prime divisor of that exponent exceeds \(p\); at \(p=29\) the only candidate is \(q=67\); at \(p=356749\) the two candidates are \(q=20783531,4780676851\). The exact finite-field powering at \(q^2\) rejects all three choices.

Thus singularity is excluded in **all actual Bands 1–9** for prime-square degrees and \(p<q\) (Bands 1–7 from #605), and in every even-degree orbit through **Band 14**. This is pointwise and applies to Q3 without needing density. It controls nonvanishing, not the unit character: an even valuation may still have square unit, and the general non-square conclusion remains open.

Lean checks the coprime order cancellation, reciprocal specialization, and the three exponent factorizations. The algebraic and quantitative linkage is written above; finite-field arithmetic is in the exact replay.

    python3 Yamamura/Research/check_relative_torsion_norm_cut.py
    python3 scripts/verify.py

Next unresolved goal: force a negative unit at some degree-adapted prime in a certified nonvanishing region, or control the remaining prime-degree orbit contributions above it.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.RelativeTorsionNormCut` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.RelativeTorsionNormCut` compiles under Lean 4.36 and is kernel-checked: coprime-order relative norm-one cancellation, reciprocal pairing, and surviving exponent arithmetic behind the composite-Frobenius exclusion extending Bands 1–9 below the root. Registered as graph node `relative-torsion-norm-cut-input`. The analytic and resultant linkage remain unformalized.
