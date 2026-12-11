# Stronger limits on growing small-prime selectors at strict-Q3 odd squares

Refs #1 (target, [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7585357749)), #202, #227, #294, #332, #334, #407, #445, #483 and #573. This refutes two **restricted selector policies**, not Yamamura. In particular neither assertion produces a rational square or proves nonsquareness of the constructed degrees.

Write \(F_n(X)=1+\sum_{j=1}^n X^j/j\), and let the strict-Q3 block of index \(k\) be
\[
 \tfrac32\,2^k<n<\tfrac74\,2^k.
\]
All logarithms below are natural. The two conclusions are independent and their constructed degrees need not coincide.

1. **Actual local squares, with a larger growing cutoff.** Given \(\epsilon>0\), there is \(c_\epsilon>0\) such that, among the Q3 blocks with integer indices \(K\le k<2K\), a fraction at least \(1-\epsilon\) for all sufficiently large \(K\) contain an actual prime square \(n=q^2\) whose discriminant is square over **every** \(\mathbf Q_p\) with \(p\le c_\epsilon\sqrt{\log n\,\log\log n}\). It is square also at the moving ramified prime \(q\). The odd-prime assertion holds factorwise, and the prime \(q\) can be replaced by any prescribed fixed prime-root exponent pattern for that part of the assertion.
2. **A full logarithmic cutoff for odd valuation.** There is an absolute \(c>0\) such that **every** sufficiently large Q3 block contains a prime square \(n=q^2\) for which **each** normalized cyclotomic factor is a unit at every odd \(p\le c\log n\). The full rational discriminant has even valuation at every \(p\le c\log n\), as well as at \(q\). The odd unit can be nonsquare; this is not the local-square statement of item 1 at the larger scale.

#407 already uses a constant-leading-band cell and the **actual** factor-degree budget to reach \(c\sqrt{\log n}\) in every large block, with additional band and dyadic statements. We keep that construction but average its cost over logarithmic degree to gain \(\sqrt{\log\log n}\) on as large a proportion of blocks as desired. We do not claim the improvement in every block, nor supersede #407's low-band controls outside the all-band range. #573 takes a different route: entire Q3 blocks can be missed by a fixed prime bank, with a weaker growing cutoff **for all odd squares in those selected blocks**, whereas here the larger cutoffs hold for specially chosen roots. #445's absence of singularities is for the highest-band selector with a different density quantifier; the logarithmic unit statement here is simultaneous at all bands and every sufficiently large block.

## Factorwise period mechanism: use only the actual band

Let \(p\le n\) be odd, \(E_p(n)=\lfloor\log_p n\rfloor\), \(b_p(n)=\lfloor n/p^{E_p(n)}\rfloor\), and \(A_p=p^{E_p(n)}F_n\in\mathbf Z_p[X]\). Over \(\mathbf F_p\), exact coefficient inspection gives
\[
 A_p=H_b(X)^{p^E},\qquad H_b(X)=\sum_{i=1}^b X^i/i=b^{-1}XK_{p,b}(X),
\]
where \(K_{p,b}\) is monic of degree \(b-1\) and has nonzero constant coefficient. For \(d>1\) odd, \(\Phi_d\) is monic with constant term 1 and even degree. Thus the resultant of \(\Phi_d\) with \(b^{-1}X\) is the square \(b^{-\varphi(d)}\). Reversing \(K\) and \(\Phi_d\) in the remaining resultant gives no sign. Multiplicities of the roots of \(K\) are taken in this product; no separability assumption on \(K\) is needed.

At one logarithmic cell keep all \(b_p\) fixed for \(3\le p\le Y\). Let \(\mathcal D_p\) be the distinct irreducible factor degrees of \(K_{p,b}\), and take the single prime-root progression \(q\equiv1\bmod M\), with
\[
 M=\operatorname{lcm}\left(2,\;\{p:3\le p\le Y\},\;
                         \{p^f-1:\ 3\le p\le Y,\ f\in\mathcal D_p\}\right),
\]
using primes \(p\) only. Empty factor sets make no contribution. For a root \(\alpha\) of \(K\) of degree \(f\), \(\alpha\ne0\), so \(\alpha^{q}=\alpha\) and also \(\alpha^{q^j}=\alpha\). For \(d=q^j\), \(j=1,2\), the value \(\Phi_d(\alpha)=\sum_{i=0}^{q-1}(\alpha^{q^{j-1}})^i\) is **1**: the geometric sum equals 1 at \(\alpha\ne1\), whereas at \(\alpha=1\) it equals \(q\equiv1\bmod p\). This holds at every root, including repeated ones. For a fixed pattern \(n=(\prod_i q_i^{e_i})^2\), impose the same congruence on each \(q_i\). Every divisor \(a\mid d\mid n\) is \(1\bmod(p^f-1)\); for \(\alpha\ne1\) the factors \(\alpha^a-1\) in the Möbius product for \(\Phi_d(\alpha)\) cancel to 1. At \(\alpha=1\) use \(\Phi_d(1)=1\) unless \(d\) is a prime power, when it is the underlying prime \(q_i\equiv1\bmod p\).

It follows for every \(d>1\mid n\) that
\[
 \operatorname{Res}(\Phi_d,A_p)\equiv (b^{-\varphi(d)})^{p^E}\pmod p.
\]
Thus this is a square unit over \(\mathbf Q_p\). The usual integer normalization \(L_nF_n\) gives the same square class because \(L_n/p^E\) is a unit and occurs to the even exponent \(\varphi(d)\); we do **not** assert its raw residue equals 1. For \(n=s^2\) odd the discriminant equals
\[
 n\,p^{E(1-n)}\prod_{1<d\mid n}\operatorname{Res}(\Phi_d,A_p),
\]
whose prefactor is a square. At the moving \(p=q\) for \(n=q^2\), the same normalized polynomial simply reduces to \(X^n\), so the factorwise units are all 1 even without unramified roots. At \(p=2\), #227's \(b=6\) mod-8 resultant and the square prefactor give an actual \(\mathbf Q_2\)-square for these Q3 degrees.

## Weighted logarithmic cells and the extra logarithm

Put \(t=\log n\). The upper bound on modulus cost at \(t\) is
\[
 \log M\le W_Y(t):=\log 2+\sum_{3\le p\le Y} b_p(e^t)\log p.
\]
Indeed the sum of the *distinct* irreducible degrees is at most \(b-1\), and \(\log(p^f-1)\le f\log p\). This is the only use of the factor degrees in the size estimate, not a claim that actual factors have any particular distribution. Use real \(e^t\) in the definition of the leading digit before choosing an integer \(n\).

For each \(p\), \(b_p(e^t)\) has period \(\log p\), and the integral over one full period is at most \(\int_0^{\log p} e^u\,du=p-1\). A length-\(T\) interval meets at most \(T/\log p+2\) periods. For \(T\ge\log Y\) we obtain
\[
 \frac1T\int_{T}^{2T}W_Y(t)\,dt
 \ll 1+\sum_{p\le Y}p
 \ll \frac{Y^2}{\log Y},
\]
using the classical Chebyshev upper bound for prime counting. This average, not an assumed equidistribution of simultaneous logarithms, gives the saving.

Here is a measure-to-block argument with full quantifiers. Q3 intervals on the \(t\)-axis have width \(\ell=\log(7/6)\), recur every \(\log 2\), and can be cut by all the leading-digit boundaries. On \([T,2T]\) there are \(O(TY^2)\) resulting cells, because \(p\) contributes at most \(p(T/\log p+2)\) jumps. Fix \(\epsilon>0\) (it suffices to take \(0<\epsilon<1\)). Markov's inequality, with a sufficiently large fixed \(A_\epsilon\), makes the set \(W_Y>A_\epsilon Y^2/\log Y\) have length at most \(\epsilon\ell T/(4\log 2)\). Discard every cell of length less than \(a_\epsilon/Y^2\); by taking \(a_\epsilon>0\) small, this loses at most the same length. Any complete Q3 block with no surviving cell contributes its **entire** width \(\ell\) to these two discarded sets. So at most \(\epsilon T/(2\log 2)\) complete blocks are lost. Apply this with \(T=K\log 2\); the \(K\) Q3 intervals with indices \(K\le k<2K\) are complete.

Take \(Y=\lfloor \gamma_\epsilon\sqrt{T\log T}\rfloor\); for large \(T\) its logarithm is comparable with \(\log T\), so \(\log M\ll A_\epsilon \gamma_\epsilon^2 T\) in each surviving cell. In the interior of that cell there is a prime-root interval \((x-h,x]\) with \(\log x\asymp T\) and \(h\gg_\epsilon x/Y^2\). For any fixed pattern, choose disjoint short intervals on the log scale for the \(q_i\), around \(\log x/E_0\), where \(E_0=\sum_i e_i\). More precisely choose distinct small offsets with \(\sum_i e_i \,\text{offset}_i=0\), and widths a sufficiently small fixed fraction of the chosen cell width divided by \(E_0\). Then all totals \(2\sum e_i\log q_i\) remain in the cell, and each prime-root interval retains \(h_i\gg_{\epsilon,(e_i)} x_i/Y^2\), \(\log x_i\asymp_{(e_i)}T\). Use a smaller \(\gamma_\epsilon\) for the fixed pattern.

The analytic input is [Thorner–Zaman, *Refinements to the prime number theorem for arithmetic progressions*, Theorem 1.1 and (1.7)–(1.8)](https://arxiv.org/abs/2108.10878). Here is the particular consequence needed. For sufficiently small absolute \(\delta>0\), any reduced class modulo \(M\le x^\delta\) has a prime in \((x-h,x]\) for large \(x\) when \(h\gg x/(\log x)^C\) with fixed \(C\). To see this, use (1.8), for instance with \(1/100\) as the fixed interval loss exponent and \(1/100\) as the theorem's epsilon; the worst \(\theta=32/37\) still leaves a fixed positive margin on shrinking \(\delta\). The exceptional-zero-case main term is positive and satisfies the theorem's size condition by (1.7)–(1.8). The relative error becomes less than \(1/2\) by choosing \(\delta\) small: the denominator in the error exponent is at most \(\delta\log x+o(\log x)\). This argument does not subtract two progression estimates for cumulative counts, which would not control the shrinking interval. Choose \(\gamma_\epsilon\) small enough that all the present moduli meet this \(\delta\). Now the progression \(1\bmod M\) has a prime in each required interval. Since \(\log n\in[T,2T]\), \(Y\ge c_\epsilon\sqrt{\log n\,\log\log n}\) for a smaller positive constant and large \(T\). This finishes item 1.

## A different use of reciprocity: force high residue degrees at every small prime

For item 2, take \(Y=\lfloor\gamma\log X\rfloor\) where \(X=2^{k/2}\), and let \(t_0\ge2\) be least with \(2^{t_0}>Y\). For every odd prime \(p\le Y\), choose a nonzero quadratic nonresidue \(a_p\bmod p\) and impose
\[
 q\equiv 1\bmod 2^{t_0},\qquad q\equiv a_p\bmod p.
\]
These form one reduced class modulo \(2^{t_0}\prod_{3\le p\le Y}p\). Its logarithm is \(O(Y)\) by Chebyshev, so with sufficiently small \(\gamma\) the same unconditional short-interval input places a prime \(q\) in the interior of the strict Q3 root interval \((\sqrt{3/2}X,\sqrt{7/4}X)\) for each large \(k\). In particular \(q>Y\). No independence of Legendre symbols for a varying prime is being assumed.

By quadratic reciprocity, \((p/q)=(q/p)=-1\) for every specified \(p\). In the cyclic group modulo \(q\), an element with nonsquare character has order divisible by the entire 2-part of \(q-1\) (Euler exponent \((q-1)/2\) does not annihilate it). Thus \(\operatorname{ord}_q(p)\ge2^{t_0}>Y\), and \(\operatorname{ord}_{q^j}(p)\) is a multiple of \(\operatorname{ord}_q(p)\). Every residual irreducible factor of \(\Phi_{q^j}\) at \(p\) therefore has degree \(>Y\) for \(j=1,2\). The normalized leading polynomial is \(H_b^{p^E}\), so its irreducible factors all have degree at most \(b\le p-1<Y\) (using \(b\le p-1\le Y-1\)); Frobenius does not create new irreducible factors. In particular, **neither factor has any support at those primes**, including all possible higher-band and repeated-root cases.

The discriminant valuation is consequently \(E(1-n)\) at those \(p\): we used \(p\nmid q\), hence the prefactor \(n\) is a unit there. The moving \(q\) and 2 have square local discriminant as above. This proves item 2 since \(\log n=2\log X+O(1)\). The method does not compute the unit squareclass at these inert primes; a negative control in the replay specifically falsifies the stronger statement that absence of residual support forces square units. Also, the two progressions in items 1 and 2 cannot simply be combined: the first may demand \(q\equiv1\bmod p\) at primes where the second demands a nonresidue.

## Replays and remaining obligation

```sh
python3 -m pip install sympy==1.14.0
python3 Yamamura/Research/check_weighted_band_prime_bank.py
lake exe cache get
lake env lean Yamamura/Research/WeightedBandPrimeBank.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The finite replay checks 48 full normalized coefficient resultants against the reversed computation (including non-unit residues). It constructs two certified Proth prime-square examples by exact band arithmetic:
- Block 641, prime root `3892604928650681498045629577897002133243012078762816878125998551265540317700302953783901972070401`: factorwise unit squares at every odd prime through 31 (and a dyadic square by #227). At 41 the reversed unit residues are 5 and 35, whose product is a nonresidue.
- Block 720, prime root `2876365483497008838933079136823153143866172103649449464599780309842908013766258136989748773755385578023550977`: neither normalized factor is divisible by any odd prime through 97. But 11 itself has **nonsquare unit**, with residues 10 and 5. This is an explicit witness to nonsquareness despite the even-valuation cutoff; the two notions of cutoff differ in the actual family.
- A small independent negative control is \(n=449^2\), \(p=29\): \(64\mid448\), \(29\) is a quadratic nonresidue modulo 449, and the nonzero reversed residues 10 and 24 have nonsquare product modulo 29.

Lean checks the geometric-period identity and its resultant consequence (including base-field descent), the period budget, the irreducible degree barrier and the full 2-part order criterion. The weighted real-variable argument, finite-field/cyclotomic reductions and integration with the analytic input are written mathematics, not a Lean endpoint.

The first remaining obligation is constructive in the opposite direction: prove a degree-uniform way to find a surviving larger prime, or a genuinely global obstruction to squareness. Item 2 is not a lower bound on the least *local* witness; item 1 is not a lower bound valid at every degree. Neither result estimates how often the full discriminant is rationally square, or implies that a prime with odd valuation exists at every constructed degree.

Recorded replay: Python 3.12.16 / SymPy 1.14.0, 1.10 s elapsed including startup, 45,444 KiB peak RSS. Lean and Mathlib 4.36.0: 8 tests, 5,690 build jobs, both kernel replays and the verifier audit passed. The module has 7 direct and 4,555 transitive imports; the fixed target remains unchanged and open.

## Lean verification status

`Yamamura.Research.WeightedBandPrimeBank` compiles under Lean 4.36 and is kernel-checked: geometric evaluation and exact prime-power resultant units in the base field, period-product bounds, degree exclusion, and the full 2-part order argument. Registered as graph node `weighted-band-prime-bank-input`. The measure argument, the cyclotomic setup, and the Thorner–Zaman application remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.WeightedBandPrimeBank` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (5,690 build jobs; kernel replays of `Yamamura.Research.WeightedBandPrimeBank` and `Yamamura.Target`; import/axiom audit clean).
