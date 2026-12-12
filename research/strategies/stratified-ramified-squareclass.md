# Whole ramified squareclasses from a stratification of the tame algebra

Refs #1, #58, #137, #344, #512, #567, #628–630. This combines the pure and mixed packet formulas into one factorization-free calculator for the **actual** rational discriminant, and gives finite certificates for stationary even-height towers. It does not select a useful prime for every prescribed degree.

## Inputs and exact strata

Take $p\ge5$, odd $m$ prime to $p$, and $N=mp^k$, $e=\lfloor\log_p m\rfloor$. Put
$$
 A_m=(X^m-1)/(X-1),\qquad D(X)=p^kF_N(X),\qquad G=p^eD.
$$
The tame algebra cut out by $A_m$ is unramified: $\overline A_m$ has distinct roots. In precision $p^K$ compute $G$ cyclically modulo $X^m-1$ by folding the original harmonic terms. After discarding zero coefficients, only indices divisible by $p^{\max(0,e+k-K+1)}$ remain. There are fewer than $p^K$ of them even for arbitrarily large $k$.

To stratify, at step $j$ let $A$ be the monic lifted factor on all surviving roots and let $B$ represent $G/p^j$ there. Form $E=\gcd(\bar A,\bar B)$ and $R=\bar A/E$ in $\mathbb F_p[X]$. The roots of $R$ have exact normalized valuation $j$, so their contribution to the tame unit product is $\operatorname{Res}(R,\bar B)$. Increase the tame valuation by $\deg E$ for this step, starting the total at $-e(m-1)$. Lift the coprime split $E,R$ to the current precision, reduce $B$ modulo the lifted $E$, divide by $p$, and continue. This gives exact strata and angular product without factoring over a finite field or lifting individual roots. If some tame roots are still unresolved at the last digit, the routine returns no answer at that precision.

The lift at precision $q=p^a$ uses a correction $\bar V\,dU+\bar U\,dV=(A-UV)/q\bmod p$ for $U,V$ the current factors. The inverse of $\bar V$ modulo $\bar U$ fixes $dU$ of degree below $\deg U$ and makes $dV$ an exact polynomial quotient; both increments preserve monicity. At each step reduction and division of $B$ loses only one digit.

## Full valuation and angular part

In the following formulas, a stratum has polynomial $R$ and original tame valuation $d=j-e$. Let $Z=\gcd(\bar A_m,H_1)$ for the full finite logarithm and $Z_{\rm sp}=\gcd(Z,X^p-X)$. The sum of the jet orders over the roots of $R$, counting residue degrees, is
$$
    U_R=\deg R+\deg\gcd(R,Z)+\deg\gcd(R,Z_{\rm sp}).
$$
Indeed generic roots have jet 1, nonsplit $H_1$-zeros jet 2 and split zeros jet 3. Thus the mixed-norm valuation at height $\ell=k-s+1$ starts with baseline $\varphi(p^\ell)d\deg R$, and for $d\ge2s+1$ the exact correction from #630 is
$$
 p^{k-s}\bigl(U_R-(p-1)(d-2s)\deg R\bigr).
$$
For parity alone an active stratum uses just $\deg R-\deg\gcd(R,Z/Z_{\rm sp})$ modulo two. This also yields an independent parity crosscheck of the full valuation accumulation.

For the pure center $c=v_p(D(1))$, the active count is $a=\min(k,\max(0,\lfloor c/2\rfloor))$ by #58/#512. Its valuation is
$$
 (p^{k-a}-1)c+\sum_{s=1}^a p^{k-s}\bigl((p-1)(2s-1)+1\bigr).
$$
When $c$ is known only to be at least $2k$, the formula is already determined. The rest of the valuation is the contribution $k-k(N-1)$ from the leading coefficient and $p^k$ scaling, the tame valuation and the mixed valuation above. Pure and mixed packets have square unit parts. The unit character of the whole discriminant is therefore the tame character multiplied by the character of $(-1)^{(N-1)/2}m$. These formulas do not label unit factors as odd-valuation witnesses.

## Finite stationary-tower certificate

At fixed precision $p^K$, rename the tame variable $Y=X^{p^k}$ in the cyclic algebra, possible since $p\nmid m$. The top band is $p^e S_m(Y)$, where $S_m=F_m-1$. In band $s\ge1$ use $j=p^{k-s}u$ with $p\nmid u$, giving
$$
 p^{e+s}\sum_{1\le u\le mp^s,\ p\nmid u}Y^{p^{-s}u}/u ,
$$
where the exponent is interpreted modulo $m$. Only $s<K-e$ remain, and the constant $p^{e+k}$ vanishes once $k\ge K-e$. Thus the entire normalized polynomial is then stationary after the Frobenius permutation, not just its norm. The jet filter is Frobenius-stable and the pure value at 1 is fixed.

If precision $p^K$ resolves every tame stratum and the pure-center value is nonzero modulo $p^K$, all original center valuations are strictly below $K-e$. At every height $k\ge\max(1,K-e)$ the wild active counts are therefore not capped, and the valuation parity and unit character are stationary on heights of the same parity (the factor $p^{k-s}$ is always odd). This certifies entire even-height towers from one finite computation, without claiming that actual integer valuations are constant. For any fixed odd-square base with a nonsquare stable class, strict Q3 is reached at infinitely many even heights by the irrational rotation of $\log_2(m p^{2h})$.

## Reproducible checks and limitation

The replay uses exact full integer resultants at bounded actual degrees to confirm both the integer valuation and the unit character, with a separate parity crosscheck. It confirms 91 exact original resultants and classifies all 101 strict-Q3 rows in the grid of primes 5 through 31, odd roots 1 through 33 coprime to the prime, and heights 2, 4, 8 using no more than four digits. It certifies 28 nonsquares, 26 with even valuation and nonsquare unit, and reports zero unknowns (the solver never labels an unresolved row). The stationary certificate gives seven even-height angular towers for (p,s)=(7,13),(13,9),(17,9),(19,7),(23,7),(29,11),(31,3), and an odd-valuation tower at (31,15), where the tame base is s². This is eight certified families, not a claim that their degrees lacked any previous proof. For the deep branch from #630, $m=475,p=11$, the mixed top packet has odd valuation but the full class is square: the odd tame and mixed bits cancel. Precision six certifies this cancellation at every even height at least four. Thus a single deep mixed packet is not itself a discriminant witness.

Lean verifies the product-correction identity for the Hensel step and the indexing/parity arithmetic. The local-field composition and solver are written and independently checked, not linked Lean endpoint proofs.

```sh
python3 Yamamura/Research/check_stratified_ramified_squareclass.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The first remaining obligation is to make this finite certification pointwise over every odd square: neither finding a ramified prime nor resolving its local class guarantees a surviving nonsquare, as the deep cancellation example shows.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.StratifiedRamifiedSquareclass` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.StratifiedRamifiedSquareclass` compiles under Lean 4.36 and is kernel-checked: the monic Hensel product correction step, mixed-depth index arithmetic, odd-sector partition, and normalization parity behind the whole ramified discriminant class solver. Registered as graph node `stratified-ramified-squareclass-input`. The local-field descent and stationary-height theorem remain unformalized.
