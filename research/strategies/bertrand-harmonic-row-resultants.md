# Bertrand row resultants for arbitrary harmonic leading digits

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7580116321)), #167, #246, #552 and #554. The new result is a uniform nonzero scalar cap indexed only by the leading digit and relative power-basis length, with an exact simultaneous-order filter. Unlike #554, it does not require \(b\le t^2\), and unlike a conductor-by-conductor norm bound it need not construct a polynomial of degree \(\varphi(d)\). It does not select a witness.

## One nonzero pair for every digit and relative length

Let \(b\ge t\ge2\). For \(i=1,\ldots,t\) set \(m_i=1+\lfloor(b-i)/t\rfloor\) and
\[
P_i(Y)=\sum_{j=0}^{m_i-1}\frac{Y^j}{i+tj},\qquad
A_i=D_i P_i,\qquad D_i=\operatorname{lcm}_{0\le j<m_i}(i+tj).
\]
The product of denominators can also be used; the Lean presentation uses the product while the replay uses the LCM. These choices differ by polynomial scalar factors whose prime support lies at most \(b\). At a Bertrand prime \(Q\) with \(b/2<Q\le b\) they differ only by units.

For a usual leading-band setting, \(b=\lfloor n/p^e\rfloor\) with \(p^e\le n<p^{e+1}\), so \(p>b\). Suppose an exact \(d\)-th root \(x\) in characteristic \(p\) annihilates the leading harmonic polynomial \(H_b(X)=\sum_{k\le b}X^k/k\), and has relative power-basis length \(t>1\) over the field containing \(y=x^t\). Grouping into \(x,x^2,\ldots,x^t\) makes each \(A_i(y)\) vanish. This is the familiar relative basis reduction from #167 and works independently of the base residue degree. If \(b<t\), independence already excludes any common zero.

Choose \(Q\) by Bertrand and let \(i\) be its unique positive representative in \(1,\ldots,t\) modulo \(t\); write \(Q=i+th\). In \(1,\ldots,b\) the only denominator divisible by \(Q\) is \(Q\) itself, with valuation one. Hence \(A_i\bmod Q=cY^h\) for \(c\ne0\). Every other \(A_j\bmod Q\) has unit constant and leading coefficients. Put \(m=m_i-1,\ l=m_j-1\), and let \(R_{ij}\) have fixed Sylvester sizes \(m,l\), as over the integers. Modulo \(Q\) it is exactly
\[
 R_{ij}=(-1)^{l(m-h)}\operatorname{lc}(A_j)^{m-h}
          c^l A_j(0)^h\ne0.
\]
The padding factor is required because the first degree can drop. Thus \(R_{ij}\) is nonzero and \(Q\nmid R_{ij}\). At any candidate prime \(p>b\) the grouped equations instead imply \(p\mid R_{ij}\). This gives a finite upper-prime cutoff for **every** \(b,t\), even \(b>t^2\). The gcd of the absolute values of all such pairs is a valid cap too.

For \(M=\lceil b/t\rceil\), each integer row coefficient is at most \(b^{m_i-1}\). Bounding the norm of each Sylvester row and using Hadamard gives
\[
 |R_{ij}|\le m_i^{l/2}m_j^{m/2} b^{2ml}
       \le M^{M-1}b^{2(M-1)^2}.
\]
In particular even a single resultant gives a bound with exponent controlled by \(b/t\), not by the conductor. This bound is generally much larger than the exact rough gcd.

## Exact combination test, including the prescribed order

Fix an anchor \(A=A_i\) as above, of degree \(m\), and order the other polynomials \(B_0,\ldots,B_{k-1}\) with a maximum-degree comparison row first. Put \(B(u)=\sum_{j<k}u^j B_j\). Use fixed nominal degrees \(m,\max\deg B_j\) for all resultants. At \(u=0\) one gets the nonzero Bertrand pair. At \(p>b\) the degree and leading coefficient of \(A\) are preserved, so loss of degree in \(B(u)\) cannot change whether the padded resultant is zero.

If there is no common root of \(A\) and every \(B_j\) in an algebraic closure, then for each root \(z\) of \(A\) the expression \(B(u)(z)\) is a **nonzero polynomial in \(u\)** of degree at most \(k-1\). The union of bad parameters has at most \(m(k-1)\) elements. Therefore one of \(u=0,\ldots,m(k-1)\) gives a nonzero resultant modulo \(p\), provided these parameters are distinct. The converse is immediate. For the \(t-1\) comparison rows, \(m(k-1)=m(t-2)<b\). Thus \(p\) divides the fixed nonzero integer gcd of the mixed resultants **if and only if** all the row polynomials have a common root in characteristic \(p\). Pairwise intersections alone are not used as a sufficient condition.

To test the actual order \(d\), set \(g=d/t\), and append \(\Phi_g(Y)\) as one more comparison polynomial. One can replace it by its remainder modulo \(A\) over \(\mathbb Q\), clearing the powers of the anchor leading coefficient from the denominators; those factors are units at every \(p>b\). The additional polynomial does not raise the maximum nominal comparison degree. Indeed the harmonic row degrees differ by at most one, and the remainder has degree \(<m\). The parameter count still fits, since \(m(t-1)<b\). At an unramified probe with the relative basis and \(\operatorname{rad}(t)\mid g\), a primitive \(g\)-th root \(y\) in this test lifts to exact order \(d\): from \(\operatorname{ord}(x^t)=g\), each prime exponent of \(t\) is added to its positive exponent in \(g\), and primes outside \(t\) keep their exponents in \(g\). Thus, on the specified relative-order stratum, the order-filtered gcd is an exact certificate for leading singularity, not merely a pairwise necessary condition. Constructing the cyclotomic remainder efficiently at very large \(g\) is a separate algorithmic question.

## A depth cap for the actual unramified value

The same Bertrand pair can be formed on all the indices through \(n\) rather than on just the digit \(b\). Index these rows \(0,\ldots,t-1\), including the constant \(1\) in the zero row. There is still exactly one denominator \(Q\) for a prime \(n/2<Q\le n\), so the row resultant remains nonzero by the same calculation. In an unramified relative integral power basis with \(y=x^t\), put \(e=\lfloor\log_p n\rfloor\). The \(i\)-th coefficient of \(p^eF_n(x)\) is \(p^e A_i(y)/D_i\). Evaluating an integral Sylvester adjugate identity \(U A_i+V A_j=R_{ij}\) at the integral point \(y\) gives
\[
 v_p(p^e F_n(x))\le v_p(R_{ij})+
          \max\{e-v_p(D_i),e-v_p(D_j)\}.
\]
For \(p>n\) the additive term is zero. This guarantees a finite choice of the cap in #552's aligned valuation setting without an extra assumption that two chosen rows are coprime over characteristic zero. It is not a ramified basis statement and does not give valuation parity.

## Exact tests and current limit

- The replay checks 423 independent Bareiss determinants and 416,160 prime-row pair reductions across 3,345 configurations with \(b\le256,\ 3\le t\le31\) odd, \(b\ge2t\). The shorter singleton region is elementary. Only \((b,t,p)=(10,3,11)\) and \((154,3,179)\) survive the pair gcd, and both survive the exact simultaneous test. The common roots are respectively \(1\) and \(103\bmod179\) of order 178. Neither supplies an odd-conductor nonsplit orbit. The actual multiplicative-order condition at the remaining row roots is checked, not inferred from a nonzero gcd.
- At the actual strict-Q3 degree \(170829^2=29182547241\), the probe \(p=1429\) has \(e=3,b=10\). The \(d=9\) relative degree is three. The first exact pair resultant \(3458180\) is divisible by 1429, but the mixed certificate and the order-filtered certificate both exclude that probe/conductor. Direct division by the two \(X^3-y\) for \(y\) of order three is an independent check. This does not evaluate the whole discriminant there.
- The Lean module checks the unique-denominator reduction, the fixed-size resultant formula, a universal nonzero harmonic pair, the common-root implication, right-padding, the sample budget, and the exact mixed-resultant equivalence over a splitting field, an exact row-root countercheck, and the strict-Q3 arithmetic. Relative-basis grouping, the arithmetic order-polynomial application, the Hadamard bound, the depth application, and the arithmetic sweep are separate prose or executable checks.

Replay (Python 3.12.16, python-flint 0.9.0):

    python3 Yamamura/Research/check_bertrand_harmonic_rows.py --bmax 256 --tmax 31
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Verification: Lean 4.36.0 via Elan, 5,420 jobs, two kernel module replays and eight harness tests passed. The module has four direct and 4,357 transitive imports. Exact Python/FLINT replay took 39.177 seconds wall time, peak child RSS 26,248 KiB.

First remaining obligation: use the exact filters to prove a degree-adaptive noncancellation theorem or a positive source of witnesses. In particular \(t=1\) (fully split) has no second row, so the present proof does not touch that sector.

## Lean verification status

`Yamamura.Research.BertrandHarmonicRows` compiles under Lean 4.36 and is kernel-checked: the row coefficient algebra, monomial collapse of the Bertrand row modulo the unique denominator prime, fixed-size resultant nonvanishing with the degree-loss factor, and the common-root interface. Registered as graph node `bertrand-harmonic-rows-input`. The finite scan, height/depth applications, and the fully split sector remain unformalized.
