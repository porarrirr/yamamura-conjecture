# Growing forbidden sets in square-root-period witness windows

Refs #1, #584, #607, #613, #637, #638. This is a uniform congruence extension of #584/#607 and a short-window application. It does not replace #613's much higher cutoff on much longer windows.

Write \(W(T)=(\log T/\log\log T)^{11}\). Fix \(C>0\) and a fixed root progression admitting odd roots. In each sufficiently large window starting at \(T\), one may forbid **any** list of primes depending on \(T\) whose odd squarefree product is at most \((\log\log T)^C\), with the following uniform conclusions:

* At width \(O(\sqrt{W(T)})\), some composite root in the progression has a genuine odd discriminant valuation outside that list.
* At width \(O(W(T)^{3/2})\), some composite root has two actual cyclotomic packets with independent parity columns outside the list. Thus there are distinct odd-valuation primes in the two packets, at least one of which contributes odd valuation to the full discriminant; both need not contribute odd valuation to the full product.

In particular, for every fixed \(A>0\), both conclusions may require all extracted primes to exceed \(A\log\log\log T\), after increasing the threshold. The conclusions apply to windows within strict Q3. Neither conclusion is about the originally prescribed degree.

## Uniform detector lemma

For fixed \(D>0\), take any odd squarefree \(K\le(\log x)^D\), put \(y=x^{10/11}\), and define
\[
 f(K_3)=\prod_{\ell\mid K,\ \ell\equiv3(4)}\frac{\ell-1}{\ell-2},
 \qquad N_0(K)=\frac{f(K_3)}{\varphi(K)}\frac{y}{(\log x)^{3/2}}.
\]
There are \(\gg_D N_0(K)\) primes \(p\in(x,x+y]\) that are \(3\bmod8\), are \(-1\bmod K\), and have \((p-1)/2\) supported on primes \(1\bmod4\). To select any fixed number of them with pairwise coprime shifted halves, one may enlarge \(K\) by a fixed primorial, without changing the uniform logarithmic-modulus conclusion (increase \(D\) if needed).

Here are the changes in [Matomäki's sieve, Propositions 6–7 and Lemmas 3–5](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Primesm2n2p1.pdf). We use the positive margin at \((\theta,\alpha)=(10/11,11/4)\) and the fixed-congruence calculation of #584. The uniformity differs from #607's growing roughness condition: here the growing part may have either odd mod-four type and has a **single prescribed congruence**, not a union of permitted classes.

1. The lower-sieve prime progression \(p=3\bmod8,\ p=-1\bmod K\) is reduced, and the divisor sieve excludes primes of \(K\). Its main factor is multiplied by \(f(K_3)/\varphi(K)\). Restrict sieve levels by a sufficiently large fixed log power so moduli \(8Kd\) fit Lemma 3. This changes the sieve parameters by \(O_D(\log\log x/\log x)\). The products in the sieve dimension bounds are uniformly dominated by the unrestricted products, since only primes are deleted. Lemma 3 yields a uniform \(O(y/\log^E x)\) remainder for any fixed \(E\): the map \(d\mapsto 8Kd\) is injective for each \(K\), and the bound there already maximizes over reduced residues.
2. The upper-sieve tail writes \((p-1)/2=n_0 p_1p_2\) with \(p_1,p_2\equiv3\bmod4\), \(p_2\ge x^{1/\alpha}\), and \(n_0\) supported on \(1\bmod4\). Force \(n_0p_1p_2=-1\bmod K\). With \(l=n_0p_2\) the modified prime scale is divided by \(\varphi(K)\), and the linear-sieve Euler product is multiplied by \(f(K)\), since no sieve prime in \(K\) now has work to do. The residue of \(lp_1\) is the fixed joint solution modulo \(4Kd\), independent of \(l\); the indicator \(l\in L,\ (l,K)=1\) has absolute value at most 1, so is allowed in Lemma 3. As in the original argument, the separate \(|L|x^{\theta_0}\) term is polynomially smaller than \(y\). Both remainder terms are \(o(N_0(K))\), since \(N_0(K)\ge y/\log^{D+3/2}x\).
3. In the upper main sum \(p_2>x^{1/\alpha}\) never divides \(K\); deleting the \(1\bmod4\) factors of \(K\) from \(n_0\) multiplies Lemma 5's asymptotic by \(P_K=1/f(K_1)\), **uniformly**. In detail, convolve the original Lemma 4 weight with \(h_K\) from the finite Euler products \((1-z)/(1+(f(\ell)-1)z)\), \(z=\ell^{-w}\), at \(\ell\mid K_1\). Its absolute prime-power coefficients are \(f(\ell)(f(\ell)-1)^{j-1}\) for \(j\ge1\). With \(k=\omega(K)=O_D(\log\log x)\), sum \(\ell^{-3/4}\) over the \(k\) distinct primes by bounding them below by the first \(k\) positive integers, not by assuming their size is small. Hence
\[
 \sum_m |h_K(m)|m^{-3/4}\le \exp(O_D(1+k^{1/4}))=(\log x)^{o(1)},
 \qquad P_K=(\log x)^{-o(1)}.
\]
For the latter bound use \(-\log P_K\ll\sum_{\ell\mid K_1}\ell^{-1}\ll1+\log(k+1)\). In the summatory convolution at \(t\ge \exp\sqrt{\log x}\), split at \(\sqrt t\): the large-\(m\) tail is \(O(t^{7/8}(\log x)^{o(1)})\), by the \(O(v)\) bound on the original summatory weight. For \(m\le\sqrt t\), the error from Lemma 4 plus expanding \(1/\sqrt{\log(t/m)}\) is \(O(t(\log t)^{-3/2}(\log x)^{o(1)})\); the same moment bound controls the extra \(\log m\). Both errors are relative \(o(1)\) against \(P_Kt/\sqrt{\log t}\). For Lemma 5 partial summation, the initial portion below \(\exp\sqrt{\log x}\) contributes \(O((\log x)^{1/4})\) before the shared logarithmic factor, because the restricted weight is at most the original positive weight, whereas the main integral is \(\asymp P_K\sqrt{\log x}\). Thus the final upper main factor is indeed \(f(K)/(\varphi(K)f(K_1))=f(K_3)/\varphi(K)\).

The leading lower and upper constants are therefore multiplied by identical positive factors. The original strict positive margin gives the detector lemma uniformly. This argument does not assert prime distribution in arbitrary power-size moduli.

### Uniform conflicts, including the primes of \(K_3\)

For a possible shared prime \(l\equiv1\bmod4\), \(l\nmid K\), \(l\le(\log x)^E\), use #584's upper-bound Selberg square in the unique progression mod \(8Kl\) with \(p\equiv1\bmod l\). In the sieve on the integers \(p\), extra forbidden residues number 2 at odd primes \(3\bmod4\) and 1 at odd primes \(1\bmod4\). Removing the primes of \(Kl\) from the product costs at most the inverse of their product of local factors. **Here the growing \(K_3\) factor must not be treated as a constant:** for primes \(q\equiv3\bmod4\) the exact local factor is
\[
 (1-2/q)^{-1}=(1-1/q)^{-1}\frac{q-1}{q-2}.
\]
The analogous one-residue factor at every \(1\bmod4\) prime is just \((1-1/q)^{-1}\). Thus combining the progression length \(y/(8Kl)\) with these factors gives the uniform upper bound \(O_D(N_0(K)/(l-1))\). In detail, take \(z=x^{1/100}\); the weighted products over permitted primes \(q\le z^\eta\) give the reciprocal Selberg denominator by Markov's bound on \(\log d\), exactly as in #584, and their full product is \(\asymp (\log x)^{-3/2}\). Local remainder \(O(z^6)\) is negligible even relative to this log-power-smaller bound. All \(q\mid Kl\) are below \(z^\eta\) eventually.

If \(K\) includes all odd primes up to \(B\), pairs sharing a prime \(l\le(\log x)^E\) cost at most \(O(N_0(K)^2/B)\). Pairs sharing larger primes cost \(O(y^2/\log^E x)\): for \(l\le y\) there are at most \(2y/l\) integers in the interval with that residue, and \(l>y\) cannot divide two distinct shifted halves. Take \(E>2D+3\). Then after fixing \(B\) large enough the conflict graph has an independent set of any prescribed fixed size, uniformly. This supplies the disjoint orders for #638; it is not inferred from the lower count alone.

## Transfer to the local witness problem

The Band-2 pocket at probe scale \(x\asymp W(T)\) from #584 is valid throughout \([T,21T/20]\). Include the fixed step's odd prime factors and, when two probes are needed, the fixed small primorial from the conflict argument. After appending the degree-dependent forbidden product, \(K\) remains at most a fixed power of \(\log x\) since \(\log x\asymp\log\log T\). The implication \(p=-1\bmod K\) makes every excluded prime \(q>2\) a quadratic residue mod \(p\) by reciprocity. Prime 2 cannot contribute odd valuation in the integer packets by the same monomial reduction at 2 as #584.

The #637 single-lattice construction then finds the full-sign witness in width \(O(\sqrt W)\). Use #638 with the pairwise-coprime orders for two packets in width \(O(W^{3/2})\). Their positivity and oddness let the observed Legendre rows be written as sums of actual prime-valuation parity columns; on forbidden primes the coefficients are zero at **both** probes. This proves the claimed actual, rather than local-unit-only, exclusions. By the elementary prime Chebyshev upper bound \(\prod_{q\le b}q\le e^{O(b)}\), setting \(b=A\log\log\log T\) gives an allowed forbidden product for each fixed \(A\).

## Replay and remaining gap

The exact replay tests local Euler and inverse-factor identities at 302 odd primes. It constructs seven actual strict-Q3 composite roots with rank two while excluding all primes up to 7, 11, 17, 23, 29, 31 and 37 respectively. It proves probe primalities, shifted-half factorizations, actual orders, Legendre symbols at every forbidden prime, band placement and the two observed packet rows, using exact Gaussian Euclidean division for the order lattices. The last root is \(143893152684891168504159042578803233\), with probes \(296844366868669619\) and \(297616123634689859\), both in Band 2 of depth 4. These finite controls do not establish the analytic uniform estimate. Lean checks the local Euler identities and the anchor band/congruence arithmetic; the analytic uniformity and actual discriminant linkage are written arguments.

    python3 Yamamura/Research/check_polylog_forbidden_gaussian_gap.py
    python3 scripts/verify.py

The remaining pointwise gap is a witness at the prescribed degree. The cutoff also cannot be raised by these estimates to a primorial beyond fixed logarithmic powers of the detector scale without revisiting the short-interval remainder.

## Lean verification status

`Yamamura.Research.PolylogForbiddenGaussianGap` compiles under Lean 4.36 and is kernel-checked: omitted-class Euler factor algebra, deleted Euler factor identities, weight-at-one corrections, and exact anchor bands/congruences behind the growing forbidden-cutoff Gaussian sieve. Registered as graph node `polylog-forbidden-gaussian-gap-input`. The sieve uniformity and discriminant bridge remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PolylogForbiddenGaussianGap` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).
