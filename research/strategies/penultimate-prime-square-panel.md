# Penultimate-digit prime-square panel in recurring Q3 windows

Refs #1, #71, #160, #572, #606, #628, #632. #71 proved reciprocal nonsingularity in the penultimate band, and #572 treats the complete 7-adic classification. Here the delta is the exact **joint prime-square** unit-sign table at 7 and 11, its arithmetic-progression density on recurring strict-Q3 windows, and an exact adjacent split obstruction. No all-degree claim is made.

## Exact local sign table

Let $n=q^2$ with $q$ an odd prime. For a fixed $p\in\{7,11\}$ suppose $p\nmid n$ and the actual leading base-$p$ digit of $n$ is $b=p-2$. Let $H_b=\sum_{i=1}^b X^i/i$ in $\mathbb F_p[X]$ and $Q=bH_b/X$ (monic). If $A=(X^n-1)/(X-1)$, the normalized critical product is $\operatorname{Res}(A,H_b)$: the Frobenius factor in the leading digit permutes the roots of $A$. Since $A(0)=1$ and $n-1$ is even, this equals
$$
 b^{1-n}\operatorname{Res}\left(Q,\ (X^n-1)(X-1)^{-1}\bmod Q\right).
$$
The inverse is valid because $H_b(1)=1$. For these two primes the exact identities $X^{2400}\equiv1\bmod Q$ at 7 and $X^{885780}\equiv1\bmod Q$ at 11 show that this scalar depends only on $q$ modulo $T_7=2400$ or $T_{11}=885780$ respectively; each $T$ is a multiple of $p-1$. For $\gcd(q,T)=1$ the scalar is nonzero: no root of $Q$ is 1, and every root order divides $T$ and thus cannot divide $q^2$. The full discriminant valuation at $p$ is then $-e(n-1)$ where $e$ is the leading exponent, and its unit sign is the quadratic character of this scalar. The valuation is even and the factor $(-1)^{(n-1)/2}n$ is a square since $n$ is an odd square.

The two periods have gcd 60, not 1. At 7 the sign is exactly balanced **inside each of the 16 reduced residue classes modulo 60**, with 20 lifts of each sign. At 11 the overall counts are 92,736 negative and 93,888 positive among reduced residues modulo its period. Pairing lifts only within the same residue modulo 60 gives the following counts among reduced classes of $L=\operatorname{lcm}(T_7,T_{11})=35,431,200$:

| sign at 7 | sign at 11 | count |
|:--:|:--:|--:|
| − | − | 1,854,720 |
| − | + | 1,877,760 |
| + | − | 1,854,720 |
| + | + | 1,877,760 |

Thus exactly $485/648$ of the reduced classes are witnessed by at least one of these two primes **when both leading bands apply**. The CRT step does not assume two independent unconstrained periods. Both signs are negative for the seed $q=113$, whose square lies in strict Q3 and has the right two leading digits.

## Infinitely many joint windows with prime-square density 485/648

Take the closed interval $I=[12600,12900]$ of degrees. It lies strictly in the interior of strict Q3 in the dyadic block $2^{13}$, the penultimate 7-band at exponent 4, and the penultimate 11-band at exponent 3. It still lies in the first two intervals after multiplication by any ratio in $[0.99,1.01]$. By simultaneous recurrence on the two-dimensional torus, there are arbitrarily large positive integers $j$ and integers $\ell,h$ with both $11^j/7^\ell$ and $11^j/2^h$ in $(0.99,1.01)$. For clarity, pigeonhole the points $(r\log_7 11,r\log_2 11)$ modulo 1 into successively smaller equal boxes and take differences of two indices in the same box. The differences can be chosen unbounded because no nonzero multiple of $\log_7 11$ is integral. No rational independence of the two logarithms is assumed.

The whole interval $11^j I$ then lies in strict Q3 at index $13+h$, the penultimate 7-band at exponent $4+\ell$, and the penultimate 11-band at exponent $3+j$. For each such $j$, the prime roots lie in the fixed-relative-width interval $11^{j/2}[\sqrt{12600},\sqrt{12900}]$. The prime number theorem for fixed arithmetic progressions modulo $L$ makes the reduced classes asymptotically equidistributed there. The finitely many primes dividing $L$ are irrelevant. Consequently, **among prime-square degrees in these growing strict-Q3 windows**, the fraction witnessed by this pair tends to $485/648$. This is not a bound on the untested remainder and does not give that fraction in every dyadic block; #606 uses a different moving Band-2 method.

## Sharp adjacent split boundary

For comparison with #71, let $g=p-1-b$ and let $x$ and $x^{-1}$ both be distinct nonzero roots of $H_b$, with $x$ of odd order. Complete-log reversal yields
$$
 H_g(x)+x^p H_g(x^{-1})=0.
$$
For $g=1$ the relation is $x^{p-2}=-1$, impossible. For $g=2$ **and split** $x\in\mathbb F_p^\times$, multiplying by $2x$ instead gives $(x+1)(x^2+x+1)=0$. The cube-root exception actually occurs: for $p=313$, the coefficients of $H_{310}$ summed by degree modulo 3 are $(157,157,157)$, so both split primitive cube roots vanish. The actual strict-Q3 odd-square degree $30516993^2=931286861762049$ has that leading digit at depth 5 and includes both cube roots in its critical set. The penultimate exclusion therefore cannot be extended one digit earlier even in the split sector. This is not a square-discriminant claim.

## Verification and scope

The replay checks all 40 and 2,916 square-exponent residue cases respectively by both a finite-field resultant and a separate multiplication-matrix determinant, and counts the reduced CRT table exactly. It also verifies seven other actual strict-Q3 prime-square controls at penultimate digits for primes 31 through 97, and the exact adjacent control. Lean checks conditional residue-cell balancing and the CRT fraction and window arithmetic; the local linkage, torus recurrence and prime-distribution argument are written, not a linked Lean endpoint.

```sh
python3 Yamamura/Research/check_penultimate_prime_square_panel.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The pointwise remainder is concrete: the $(+,+)$ classes alone occupy $163/648$ of these windows, and this pair of leading bands does not occur in every block. One needs a moving prime or a structural witness that covers the survivors.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PenultimatePrimeSquarePanel` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.PenultimatePrimeSquarePanel` compiles under Lean 4.36 and is kernel-checked: shared-cell sign balance, CRT coverage arithmetic `485/648`, seed-window data, and the adjacent p−3 strict-Q3 obstruction behind the joint angular panel. Registered as graph node `penultimate-prime-square-panel-input`. The local/analytic linkage and recurrence arguments remain unformalized.
