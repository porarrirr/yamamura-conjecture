# Whole ramified discriminant classes in leading-digit-sized quotients

Refs #1, #202, #249, #391, #512, #630–631. #391 already supplies an arbitrary-depth small tame GCD filtration and a wild coefficient filtration. The delta is to replace the latter by the closed pure and mixed packet laws and join them to the tame filtration, so that **both bits and the exact valuation** require no large wild cyclotomic or coefficient scan. This is not a selector that finds a prime for each degree.

## Compressed initial step

Let $p\ge5$ be prime, $p\le n$, and $n=mp^k$ odd with $p\nmid m$. Put $e=\lfloor\log_p m\rfloor$, $E=e+k$, and $b=\lfloor n/p^E\rfloor$. Use the tame variable $Y=X^{p^E}$; the exponent is invertible modulo $m$, so this relabels the tame roots. The normalized critical value $G=p^EF_n$ reduces to $H_b(Y)=\sum_{i=1}^bY^i/i$. Set $A=(Y^m-1)/(Y-1)$, $H_0=bH_b$ (monic), and $Z=\gcd(A,H_0)$ in $\mathbb F_p[Y]$. Despite $A$ having degree $m-1$, one obtains $A\bmod H_0$ by taking $Y^m-1$ modulo $(Y-1)H_0$ and then dividing that remainder by $Y-1$. The division is exact, with no coprimality requirement at $Y=1$. This computes $Z$ without forming $A$.

For the initial regular angular unit, similarly compute $A/Z\bmod H_0$ by taking the remainder of $Y^m-1$ modulo $(Y-1)ZH_0$, then dividing by $(Y-1)Z$. If $d=m-1-\deg Z$, reciprocity and the scalar normalization give the exact regular product as
$$
 b^{-d}(-1)^{bd}\operatorname{Res}\bigl(H_0,\ (A/Z)\bmod H_0\bigr).
$$
It is nonzero because $A$ is squarefree and $Z$ removes its common roots with $H_0$. Here $\deg Z\le b-1$ since $Y\mid H_0$ and $0\notin A$; the largest initial power modulus has degree at most $2b$.

## Isolated Hensel factors and closed wild correction

For an isolated residue factor $Q\mid (Y^m-1)$, compute its residue cofactor modulo $Q$ by taking $Y^m-1$ modulo $Q^2$ and dividing by $Q$. The cofactor is invertible modulo $Q$ by separability. At each lift step for a monic $U$ already known modulo $q=p^a$, calculate $(Y^m-1)\bmod U$ modulo $pq$ by binary modular exponentiation. Divide by $q$ and multiply by the inverse residue cofactor modulo $Q$ to obtain the correction $dU$, then replace $U$ by $U+q\,dU$. This gives the unique monic factor lift to the next precision without lifting or constructing its large complement. The same procedure lifts smaller nested singular strata.

To evaluate $G$ on a lifted factor at precision $p^K$, only $j$ divisible by $p^t$, $t=\max(0,E-K+1)$, can survive. Reindex those terms by $j=p^ti$. There are fewer than $p^K$ such terms and the exponent for each step is $p^{t-E}\bmod m$ in the variable $Y$. This exponent is valid because the lifted factor divides $Y^m-1$. The pure center uses the same sum at $Y=1$ (or is omitted when $k=0$). Successive gcd, monic reduction, and coefficient division as in #391/#631 determine every tame stratum using only factors of $Z$. An unresolved stratum returns no answer at that precision.

Use #631's valuation formula with two filters on $Z$: the full finite-log zero filter and its split subfilter. These are evaluated modulo $Z$, not via a degree-$m$ auxiliary. A stratum with tame valuation $d$ activates the exact mixed corrections of #630 at $d\ge2s+1$, and the pure correction at 1 uses #58/#512. No wild coefficient scan is involved. Only the tame regular and singular unit resultants contribute to the unit character, besides the sign and the unit of $n$. The largest polynomial modulus used by the solver, including isolated factor lifts, has degree at most $2b\le2(p-1)$; the precision $K$ is adaptive and is not claimed to be uniformly bounded. The proof also covers $k=0$, when no ramification correction applies.

## Large actual certificates and independent checks

The default script gives 102 independent exact full original resultants, comparing both the integer valuation and the unit character; it separately rechecks the past deep mixed cancellation at $n=475\cdot11^4$. Two much larger strict-Q3 odd squares, of 453 and 383 decimal digits, have square discriminant in each of the local fields for primes $5,7,11,13,17,19,23,29$. They are respectively **nonsquare in $\mathbb Q_{31}$ and $\mathbb Q_{37}$**, with even valuation and nonsquare unit in both cases. Each witnessing prime divides its degree to exponent 24. At 31 the leading digit is 11 and the singular factor is linear, resolved at precision three (depth 2, angular norm 15); at 37 it is 13 and the singular factor is quadratic, resolved at precision two (depth 1, angular norm 13). These are certificates at prescribed degrees, not a claim to be first coverage of a numerical range. They do not exclude witnesses at unchecked primes. The giant integer inputs are reconstructed exactly from integer square roots and explicit periodic offsets; no decimal approximation is used. An independent Newton root lift inside a fixed unramified algebra checks the giant singular residues using a different denominator-layer evaluation, and the full angular and valuation equalities are asserted.

Lean proves the degree and cyclic exponent facts and the quotient derivative algebra; the blocking, Hensel recursion, and wild norm composition are written proofs backed by exact arithmetic, not linked Lean endpoints.

```sh
python3 Yamamura/Research/check_digit_sized_whole_squareclass.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

First unresolved: use the now degree-independent test to force a useful *moving* prime, especially for prime-square degrees whose single ramified prime cannot be expected to witness nonsquareness.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.DigitSizedWholeSquareclass` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.DigitSizedWholeSquareclass` compiles under Lean 4.36 and is kernel-checked: the cyclic quotient derivative identity, cyclic exponent reduction, and digit-sized modulus bound `b+z+1≤2b` behind whole ramified squareclass computation in small quotients. Registered as graph node `digit-sized-whole-squareclass-input`. The local-field linkage remains unformalized.
