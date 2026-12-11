# Sublinear-in-prime split harmonic evaluation

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7622583030)), #21/#64/#642/#650. #650 removes the large degree from the explicit loop but still sums complete denominator blocks in \(O(p)\) work. Here the evaluated blocks themselves have an exact baby-step/giant-step algorithm. The result is a larger usable range for an already chosen local probe, not a way to prove one exists at every degree.

## Weighted rational baby steps

For the unit denominators \(s+j\), \(1\le j\le r<p\), choose width \(B=\lfloor\sqrt r\rfloor\) for \(r>0\). Form
\[
 Q(X)=\prod_{i=1}^B(X+i),\qquad \frac{P(X)}{Q(X)}=\sum_{i=1}^B\frac{a^i}{X+i}.
\]
The rational product tree merges two children by \((P,Q),(U,V)\mapsto(PV+UQ,QV)\). At each complete block \(j=tB+i\), evaluate at \(X=s+tB\) and multiply by \(a^{tB}\). Treat the final shorter block directly. For reciprocal powers, normalized derivatives satisfy
\[
 \frac1{h!}(P/Q)^{(h)}=P_h/Q^{h+1},\quad
 P_{h+1}=(P_h'Q-(h+1)P_hQ')/(h+1),\quad P_0=P.
\]
Multiplication by \((-1)^h\) recovers the \((h+1)\)-st reciprocal power. The precision is restricted to \(k<p\), so all derivative divisors are units. Evaluate \(P_h,Q\) simultaneously at the progression via a monic remainder tree; even over \(\mathbb Z/p^m\) no division by point differences is needed. Batch-invert the nonzero unit denominator values with one inversion. See [FLINT's fast multipoint evaluation](https://flintlib.org/doc/fmpz_mod_poly/_fmpz_mod_poly_evaluate_fmpz_vec_fast.html) for the library primitive; the rational numerator and p-adic reductions here are separate.

## From bounded rows to the full normalized harmonic value

For a split Teichmüller point \(z\) and normalized \(p^e F_n(z)\bmod p^k\), group indices by denominator valuation \(e-t\). With \(a=z^{p^{e-t}}\), \(m=k-t\), \(J=\lfloor n/p^{e-t}\rfloor\), the stratum contributes \(p^t\sum_{j\le J,p\nmid j}a^j/j\) using modulus \(p^m\). The constant term \(p^e\) is retained. Write \(J=Np+r\). Expanding \(1/(p\ell+i)\) in \(\ell\) as in #650, the complete contribution is
\[
 \sum_{h=0}^{m-1}(-p)^h\left(\sum_{\ell<N}\ell^h(a^p)^\ell\right)
       \left(\sum_{i=1}^{p-1}a^i/i^{h+1}\right).
\]
The first factor uses binary moment concatenation and the second factor uses the weighted product tree. Use a separate shifted weighted prefix for the final \(r\) terms. With quasi-linear polynomial multiplication and soft logarithmic factors, at fixed precision this costs \(\widetilde O(\sqrt p+\log n)\) modular operations; a uniform loose bound is \(\widetilde O(k^3(\sqrt p+\log n))\). The implementation is for split points; the blowup in \(p\) is reduced, not removed.

## Actual local certificates

The large split examples use Band 2, \(2p^e\le n<3p^e\), \(n=s^2\) odd, \(p\nmid s\) and \((-2)^n=1\bmod p\). The only marked root is \(-2\bmod p\) since \(p^e F_n\bmod p=(X(X+2)/2)^{p^e}\); its normalized valuation is therefore the normalized resultant valuation. The complementary residue is \(-n/3\), by removing \(X+2\) from \(S_n=(X^n-1)/(X-1)\) in the residue field, using quotient values \(1/2\) at 0 and \(S_n'(-2)\) at \(-2\), and the leading scalar \(2^{-(n-2)}\). This has class \([-3]\) because \(n\) is square. At odd-square degrees the rational discriminant differs from the normalized resultant by a rational square, since \(F_n'=S_n\), the sign is positive, and the factors \(n\) and \(p^{e(n-1)}\) are squares. A normalized valuation of one gives a local nonsquare independently of its unit.

The large probes are trial-division certified and use exact dyadic intervals. Their first digits are independently recomputed using [#21](https://github.com/porarrirr/yamamura-conjecture/pull/21)'s Fermat-quotient formula with a different block width; the \(10^{10}\)-scale example also uses the inverse complementary prefix and complete-log binomial identity. The checker includes 288 weighted-prefix controls (each at three widths) and 72 fully naive original-polynomial evaluations. Direct dense evaluation of one million terms agrees with the fast integral construction.

| Probe prime | Odd root | Dyadic index | Precision | Nonzero first digit |
|---:|---:|---:|---:|---:|
| 1000003 | 1414502829 | 60 | 4 | 578499 |
| 100000123 | 1434418416655 | 80 | 3 | 70875091 |
| 10000000019 | 1452275002614095 | 100 | 3 | 2921170883 |
| 1000000000091 | 1470736500132366285 | 120 | 2 | 943959951809 |

All four have harmonic height 3. The last uncombined trial run took about 107 seconds for the trillion-scale probe with peak RSS under 0.7 GiB. The million-term dense comparison was about 0.55 s versus 0.0053 s in the same run; these are local benchmarks, not asymptotic guarantees.

There are also opposite full classes at the same large probe \(p=1000003\), \(e=7\), \(K=140\), second digit \(r=245811\), and successive third digits \(u=0,1\). The roots \(1498618505494039026045\) and \(1498618505494373026713\) both give normalized valuation 2, with marked units 854314 and 658593. The complementary class \([-3]\) makes the first full class square and the second nonsquare. The common cancelled first digit is independently verified with dense denominator blocks, and both final actual jets are verified with the product tree.

Replay:
    
    python3 Yamamura/Research/check_sqrt_prime_jets.py
    python3 scripts/verify.py

Lean checks the scalar merge and ring identities; the local-field/resultant linkage and the complexity bound are written mathematics and the computation is external. Remaining: the degree-adapted prime selection problem, not the cost of one chosen probe.
