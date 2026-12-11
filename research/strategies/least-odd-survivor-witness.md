# Four pointwise least-witness families inside the three-prime survivors

Refs #1, #569, #606, #607, #632, #634. Exploration only.

On one common sequence of arbitrarily large, fixed-relative-width intervals strictly inside Q3, there are four explicit reduced root progressions of prime-square degrees \(n=q^2\), with least **odd** local nonsquare prime respectively **17, 19, 23, 37**. Each progression is pointwise: any integer root in the progression whose square is in the corresponding interval has that least odd witness. The prime-root subset is infinite in every progression. In particular these are genuine survivors at 7, 11 and 13, not singular cases that were merely missed by a sufficient test. All four families have the same leading digits at every tested prime through 37, so those digits alone do not determine the least odd witness. This does not make any claim at 2 or cover every survivor.

| Least odd witness | Root residue | Modulus |
| --- | ---: | ---: |
| 17 | 74983227918661 | 79328720671200 |
| 19 | 2454844848049733 | 10074747525242400 |
| 23 | 3014804354895526769 | 18305816253365440800 |
| 37 | 343729455258737374618651336744387754735071107118175731 | 436470684634636564159499931846016312701216940654492800 |

## Local witness proof

For an odd square \(n=q^2\), an odd \(p\nmid n\), and actual \(p\)-leading digit \(b=\lfloor n/p^e\rfloor\), set \(A_n=(X^n-1)/(X-1)\) and \(Q=b\sum_{i=1}^b X^{i-1}/i\) over \(\mathbb F_p\). The normalized coefficients of \(p^e F_n\) reduce to \((XQ/b)^{p^e}\); Frobenius permutes the roots of the separable polynomial \(A_n\). Taking the product over these roots and swapping the resultant gives \(b^{1-n}\operatorname{Res}(Q,A_n)\). Precisely, \(A_n=F'_n\), and \(\operatorname{disc}F_n=n\prod_{A_n(\zeta)=0}F_n(\zeta)\) because \(n\equiv1\bmod4\). Thus if \(\operatorname{Res}(Q,A_n)\ne0\bmod p\), the valuation is \(-e(n-1)\), which is even, and the normalized unit has the Legendre sign of this resultant: both \(n\) and \(b^{1-n}\) are nonzero squares mod \(p\). Positive therefore means *square in* \(\mathbb Q_p\), not inconclusive.

Each row of the replay checks \(X-1\) invertible and \(X^T=1\bmod Q\); the 19-adic period includes 19 to account for two repeated factors. It computes the norm using the reduced exponent and a resultant, and independently using a binary geometric sum at the **full** exponent and a multiplication determinant. Root congruence mod \(M\), a multiple of all relevant \(T\)'s and tested primes, preserves the reduced square exponent, ensures \(p\nmid n\), and preserves all these signs whenever the leading digits agree. There are 28 rows across the four anchors. The anchor prime roots are 99 digits and checked with Python-FLINT's [proved primality routine](https://flintlib.org/doc/fmpz/fmpz_is_prime.html). This primality test is separate from Lean and is not needed to make the infinite progressions: all four residues are reduced. The check at 3 uses the previously established odd-square local square property in #569. The first negative units (omitting the nonzero square factor) are respectively \(5,3,10,29\).

## One common sequence of recurring windows

Use the band rows in the replay: at \(p=5,7,11,13,17,19,23,29,31,37\) the digits are \(2,5,9,5,13,12,4,6,24,5\). At the seed exponents in the program the intersection \(J\) of those ten intervals and the \(K=653\) Q3 interval has positive length, with all four anchors in its interior. Let \(I\) be the exact closed interior subinterval from the checker. Simultaneously approximate \(j\log_p 11\) by integers for every prime above other than 11 and also for base 2, via pigeonholing points in a torus. This is possible to any precision with unbounded \(j>0\): otherwise some fixed \(j\) matches every coordinate exactly, impossible at base 2. At 11 the shift already is \(j\). The positive margins of \(I\) suffice to keep every \(11^j I\) in the same translated band pattern and in one Q3 block, whenever all the approximations are close enough. Relative width does not change. The [fixed-modulus prime number theorem for arithmetic progressions](https://dlmf.nist.gov/27.11#E13), applied to the square-root windows, gives infinitely many prime roots in each progression along these windows. No logarithmic independence is needed.

Lean checks exponent transport, reduced residues, anchor bands and the four final Legendre exponentiations. The finite-field polynomials and primalities are independently replayed in Python, and the local/analytic link is written here. No formal endpoint or selected-route change.

    python3 Yamamura/Research/check_least_odd_survivor_witness.py
    python3 scripts/verify.py

First unresolved obligation: select an odd witness on the other root classes without extending a fixed list indefinitely. In particular, #607's density-one theorem still permits pointwise exceptions; the exact witnesses here do not close that gap.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.LeastOddSurvivorWitness` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.LeastOddSurvivorWitness` compiles under Lean 4.36 and is kernel-checked: square-exponent residue transport, reduced root classes, shared band arithmetic, and the four witness character certificates (least odd nonsquare primes 17/19/23/37). Registered as graph node `least-odd-survivor-witness-input`. The local norm linkage and recurrence/PNT transfer remain unformalized.
