# A quartic character of the hypothetical square root in strict Q3

Exploration on [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), in the fixed-polynomial problem. In contrast to simply checking that the determinant is a 2-adic square, this computes a global constraint on **half the valuations** at the odd primes. The constraint is not one of the two Hasse signs of #693, and rejects the one-site synthetic model of #720 if that site is supposed to account for the complete odd support of a rational square. It does not reject a completion with additional sites.

Let \(n\) be an odd square in strict Q3, \(M=2^{\lfloor\log_2n\rfloor}\), \(L=\operatorname{lcm}(1,\ldots,n)\), and \(W=\prod_{z^n=1,z\ne1}(LF_n)(z)\), the positive integer in the resultant formula. For odd square \(n\), \(W\) is a rational square exactly when the discriminant is. Write \(\rho:(\mathbb Z/16)^\times/\{\pm1\}\to\mathbb Z/4\) for the character with \(\rho(3)=1\), and \(h=\lfloor16n/M\rfloor\). For \(n>25\), the exact results are

| \(h\) | 24 | 25 | 26 | 27 |
| --- | --- | --- | --- | --- |
| \(W\bmod32\) | 25 | 9 | 1 | 17 |
| Allowed \(\sqrt W\bmod16\) if square | \(\pm5\) | \(\pm3\) | \(\pm1\) | \(\pm7\) |
| \(\sum_{p\mid W}\rho(p)v_p(W)/2\bmod4\) if square | 3 | 1 | 0 | 2 |

At \(n=25\), the residue is 25 instead (root class \(\pm5\)). Every \(p\mid W\) is odd. A violation of the corresponding last row, when all the exponents are even, is an exact contradiction.

### Dyadic proof

The smallest odd square in the strict band is 25, hence \(M\) is divisible by 16. Work in the unramified cyclotomic algebra at 2 and set \(x=z^{M/16}\), which permutes the nontrivial \(n\)th roots. Modulo 32, \(MF_n(z)/x^{16}\) equals \(\sum_{j=1}^{h}c_j x^{j-16}\), where \(c_j=2^{4-v_2(j)}(j/2^{v_2(j)})^{-1}\) in \(\mathbb Z/32\). Terms not at indices divisible by \(M/16\), and the constant term \(M\), vanish modulo 32, except when \(M=16\), where the constant term is 16. For that case include \(16x^{-16}\). It changes the inverse-pair product by \(16(x^{16}+x^{-16})\) modulo 32 because the other row is a monomial modulo 2 after division by \(x^{16}\). Its contribution changes the total by \(-16\). **Accordingly the table above is for \(M\ge32\); at \(n=25\) the residue is \(9+16=25\bmod32\)**, square-root class \(\pm5\). (The computation below checks this exception by a second resultant.)

For \(M\ge32\) pair \(x\) with \(x^{-1}\). The monomial factors cancel. The pair polynomial is 
\[
P_h(x)=d_0+\sum_{k=1}^{h-1}d_k(x^k+x^{-k}),\qquad
d_k=\sum_{j=1}^{h-k}c_jc_{j+k}\pmod{32}.
\]
Its constant is 25, the sums of nonconstant one-sided coefficients are \(24,8,16,0\bmod32\), and it has form \(1+4E_x\) with \(E_x\equiv T(x):=x^{12}+x^{-12}+x^{16}+x^{-16}\pmod2\). The finite coefficient identities are checked in Lean. Write \(m=(n-1)/2\). Summing \(x^k+x^{-k}\) over inverse pairs gives \(-1\) for \(0<k<n\); here \(n\ge49>h-1\) when \(M\ge32\). Also \(m\equiv0\bmod4\), so \(24m=0\bmod32\). Thus \(4\sum E_x\equiv-\sum_{k>0}d_k\bmod32\). The pair trace of \(T\) is \(-2\); that of \(T^2\) is \(4m-6\) since its nonzero exponents have absolute values \(4,24,28,32\), none a multiple of any odd square \(n\ge25\). Newton's identity gives \(e_2(T)=5-2m\), odd. Therefore
\[
\prod_{\{x,x^{-1}\}}(1+4E_x)\equiv1-\textstyle\sum_{k>0}d_k+16\pmod{32}.
\]
The scale \((L/M)^{n-1}\) is 1 modulo 32, since \(L/M\) is odd and \(8\mid n-1\). This proves the table (with the stated exception). An odd integer square determines its square-root class up to sign modulo 16; this is checked on all 32 residues.

### An imbalanced split prime is forced, not just an additional norm factor

Under the hypotheses of #717, \(n=q^{2a}\) is strict Q3, \(q\equiv17\bmod24\), and \(D\) is the quadratic descent with \(N(D)=W\), scalar content \(g\), and under the square hypothesis \(g\equiv5\bmod8\). Suppose \(h=26\) or 27. Then \((2/\sqrt W)=+1\) but \((2/g)=-1\), so \((2/(\sqrt W/g))=-1\), with the notation the Jacobi symbol for positive odd denominators. In particular there is an odd \(p\) with \((2/p)=-1\) and \(v_p(\sqrt W/g)\) odd. At inert primes the exponent is zero; the only ramified prime \(q\) is 1 mod 8 and cannot contribute. At split \(p\), write \(a_p,b_p\) for the two branch valuations of \(D\). Then 
\[
v_p(\sqrt W/g)=\frac{a_p+b_p}{2}-\min(a_p,b_p)=\frac{|a_p-b_p|}{2}.
\]
Thus a split \(p\equiv3,5\bmod8\) must have \(|a_p-b_p|\equiv2\bmod4\). This is separate from the equal odd depths forced by the old scalar-content condition. The order of \(p\) modulo \(q\) cannot be divisible by 4, because each ideal exponent upstairs contributes a multiple of the odd-prime residue degree \(\operatorname{ord}_{q^j}(p)\) to its quadratic branch, and this is a multiple of \(\operatorname{ord}_q(p)\). In particular the theorem does not assume odd order: there is a distinct order-\(2\bmod4\) sector.

At \(q=953\), \(n=908209\), \(h=27\). The actual square-local collision \(p=1907\) has quadratic depths \((1,1)\), hence cannot meet the new imbalance condition. It contributes class \(\rho(1907)=1\) to the quartic row, so the other odd primes must contribute a further class 1. In particular the one-prime model of #720, which has total valuation 2 at one \(p\equiv5\bmod8\), cannot be promoted to complete support under the square hypothesis. A two-root local model alone is not contradicted. Moreover, a complete below-degree check of the newly eligible sector at 953 shows that 1907 is the only contact: if \(P=p^e\) is the largest \(p\)-power at most \(n\), \(b=\lfloor n/P\rfloor\), then the harmonic support is the gcd of \(H_b=\sum_{j=1}^b X^j/j\) with \(X^n-1\) off 1. Its nonzero factors have degree at least \(\operatorname{ord}_q(p)\), and \(H_b/X\) has degree \(b-1\). The residue order must divide 238; eliminating by this degree bound leaves 215 exact gcds. At 1907 both roots are genuinely of order 953, are in opposite quadratic labels and have nonzero divided digits 551 and 404. Consequently **a second, imbalanced prime past \(n\)** is necessary under the global square hypothesis, independently of whether it equals the septic mark of #718. The known nonsquare at \(p=19\) from #717 remains a separate individual witness.

Remaining: for genuine harmonic values, show that the required \(2\bmod4\) split imbalance with \((2/p)=-1\) gives a nonsquare normalized unit or leaves uncancelled odd valuation, uniformly. #719 already has genuine even-imbalance/square-local examples, so the valuation shape alone is not sufficient. There is no assertion of a new odd rational valuation or of the final conjecture here.

Checks: `python3 Yamamura/Research/check_dyadic_square_root_parity.py`; `python3 scripts/verify.py`. Lean checks the truncation of the product expansion, the Newton arithmetic, the coefficient table, and exact square-root classes, not the number-field/trace argument or gcd certificates.
