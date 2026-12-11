# Maximal leading digit: exact regular angular class and singular rescue

Refs #1, #523, #624, #626–627. This treats an actual leading digit, with no fixed-prime selector promised. The global endpoint is unchanged.

## Reciprocal finite-log reduction

Let $p$ be odd, $n$ odd, $p\nmid n$, and $e\ge1$ with $\lfloor n/p^e\rfloor=p-1$. Over $\mathbb F_p$ set $H(X)=\sum_{i=1}^{p-1}X^i/i$, $A=(X^n-1)/(X-1)$ and $Z=\gcd(A,H)$ monic. Let $C=Z(1)Z(-1)\ne0$. Then the exact squareclass of the regular residual product is
$$
 \left[\operatorname{Res}(A/Z,H)\right]=[n/C]\quad\text{in }\mathbb F_p^\times/\mathbb F_p^{\times2}.
$$
In particular, this computes the regular angular correction even when it is nonsquare. The formula does not extend by treating a singular root as a unit.

**Proof.** Reindexing $i\mapsto p-i$ gives $H(x^{-1})=-x^{-p}H(x)$. Thus the regular roots of $A$ are stable under inversion. Choose $k$ with $2k\equiv p\bmod n$. The function $x^{-k}H(x)$ is inversion-odd, so $V(x)=x^{-k}H(x)/(x-x^{-1})$ is inversion-even on these roots. This denominator is nonzero because $n$ is odd and $1$ is excluded. Each pair contributes $(x-x^{-1})(x^{-1}-x)V(x)^2$. Frobenius permutes the pairs, so their $V$-product lies in $\mathbb F_p^\times$. For $R=A/Z$, the product of $x-x^{-1}$ over every regular root is $R(1)R(-1)$: the product of the $x$ is 1 by inversion, and $(1-x)(-1-x)=x^2-1$. Finally, $A(1)=n$ and $A(-1)=1$.

Now take each root $\zeta$ of $A$ in the unramified lift and set $G(\zeta)=p^eF_n(\zeta)$. Its reduction is $H(\bar\zeta^{p^e})$, so Frobenius permutes the regular and singular factors and preserves their total residual products. The discriminant identity is $\operatorname{disc}(F_n)=(-1)^{(n-1)/2}n\prod_{\zeta\ne1}F_n(\zeta)$, from $F_n'=A$ and its leading coefficient 1. Let $S$ be the product of $G(\zeta)$ for the roots lifting $Z$; it belongs to $\mathbb Q_p$ by Galois stability. The resulting local squareclass is exactly
$$
    [\,(-1)^{(n-1)/2}\,S/\widetilde C\,],
$$
where $\widetilde C$ is any unit lift of $C$. Indeed $p^{e(n-1)}$ and the remaining $n^2$ factor are squares. Thus whenever $Z=1$ and $n\equiv1\bmod4$, the whole discriminant is a square in $\mathbb Q_p$ even when $n$ is not a square. If $n\equiv3\bmod4$ the regular squareclass is the class of $-1$. No analogous regular-prime conclusion is claimed when $p\mid n$.

## Actual singular witnesses of even valuation

For the six strict-Q3 odd-square controls with quadratic $Z=X^2+cX+1$, the exact two-digit computation lifts both roots simultaneously into a quadratic etale ring over $\mathbb Z/p^2$. A Newton step using the inverse derivative $x/n\bmod p$ for $X^n-1$ gives the lift. Only terms with $p^{e-1}\mid j$ survive in $G\bmod p^2$; their coefficients are $p/k$ when $j=p^{e-1}k$ and $p\nmid k$, and $1/(k/p)$ otherwise. Include the constant $p$ when $e=1$. The output $G/p=u+vx\bmod p$ has norm $N=u^2-cuv+v^2$; $N\ne0$ certifies both normalized valuations exactly one. The full discriminant valuation is therefore $2-e(n-1)$, even. The angular character is $\chi_p(N/(4-c^2))$.

| $n$ | $p$ | $e$ | $c$ | $N$ | $C$ | Full angular character |
|--:|--:|--:|--:|--:|--:|--:|
| 13689 | 11 | 3 | 1 | 2 | 3 | -1 |
| 832957321 | 61 | 4 | 16 | 26 | 53 | +1 |
| 824651058609 | 97 | 5 | 18 | 35 | 68 | -1 |
| 1661894831025 | 109 | 5 | 84 | 103 | 33 | +1 |
| 6597320675625 | 137 | 5 | 4 | 60 | 125 | -1 |
| 12595401 | 233 | 2 | 109 | 186 | 6 | +1 |

Thus three actual non-square discriminants are certified **by units at primes with even discriminant valuation**; these are new certificates, not a claim that the degrees were otherwise uncovered. Positive and negative controls test the regular correction. The six lifts are independently repeated with a changed integral presentation of the etale ring; the $p=11$ calculation is also independently replayed by a direct original-denominator scan modulo the exact cyclotomic $\Phi_3$.

## An infinite strict-Q3 family with the same angular witness

Take $n=s^2$ with $s\equiv117\bmod1320$ and
$$
   113\cdot11^{e-1}\le s^2<114\cdot11^{e-1},\qquad e\ge2.
$$
The full nonzero roots of $H$ for $p=11$ have orders dividing 120 (the exact factor list consists of $X$, $X-1$, and four irreducible quadratics, including $\Phi_3$). Hence $n\equiv117^2\bmod120$ fixes the singular gcd to $\Phi_3$ from the checked anchor, and $11\nmid n$. The two-digit quadratic value only depends on the fixed upper cutoff 113 and the twist $\zeta^{11^{e-1}}$. On $\Phi_3$ this twist changes at most by conjugacy, so the norm is always 2. The regular correction is 3, and $2/3=8\bmod11$ is a nonsquare. This proves the family has even valuation and nonsquare angular part at 11.

Infinitely many of these degrees are in strict Q3. Since $\log_2 11$ is irrational, the fractional parts of $\log_2 113+(e-1)\log_2 11$ are dense. Infinitely often the **whole** interval falls between $(3/2)2^K$ and $(7/4)2^K$ for some integer $K$: the allowable interval for the scaled lower endpoint has interior $(3/2,(7/4)(113/114))$. Its square-root width grows as $(\sqrt{114}-\sqrt{113})11^{(e-1)/2}$, so eventually contains roots of the required progression. This uses a fixed prime to certify a family, not a fixed-prime bank as a pointwise strategy. The script checks 42 explicit epochs through $e=200$.

## Reproduction and remaining gap

Independent finite-field resultants: 6,956 checks through $p=157$ and odd $n\le401$, including 94 singular controls and 40 where the regular product is itself nonsquare. Four exact rational discriminant-product controls use integer resultants before taking local squareclasses. Lean verifies the pair algebra, cancellation of the rational factor and anchor arithmetic; the full descent and local transfer are written proofs rather than a linked Lean endpoint.

```sh
python3 Yamamura/Research/check_maximal_digit_angular.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The remaining obligation is a pointwise selector: find a prime with a surviving class for each degree, including degrees outside all these angular cylinders.

## Lean verification status

`Yamamura.Research.MaximalDigitAngular` compiles under Lean 4.36 and is kernel-checked: signed-ratio inversion pairing, angular cancellation algebra, nonsquareness of 8 mod 11, and the strict-Q3 controls behind maximal-digit angular witnesses. Registered as graph node `maximal-digit-angular-input`. Angular descent and the infinite-family linkage remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.MaximalDigitAngular` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).
