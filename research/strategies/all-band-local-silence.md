# Actual contact-free local squares in every large Q3 block

Exploration on [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), comparing #573/#713 (many recurrent all-Band-1 blocks) and #858 (two simultaneous shared-odd cancellations). This result permits **every** actual leading band and makes the obstructed prime range grow in **every** sufficiently large block. It is an obstruction to bounded-height witness selection, not an exclusion of global squares.

## Local lemma

Write `F_n = 1 + sum X^i/i`, `G_n = (X^n-1)/(X-1)`. Let p be odd, assume n >= p, and write `P=p^e <= n < pP`, `b=floor(n/P)`. Over Z_(p), the coefficients of `P F_n` are integral and the reduction is `H_b(X)^P`, where `H_b = sum_{i=1}^b X^i/i` in F_p[X]. Indeed the only denominators with p-part P are iP with 1 <= i <= b, and the constant P vanishes. Do not use this formula at e=0 without keeping the constant. Since G_n is monic, its resultant against a second input is the norm in the monic quotient, commutes with reduction even if the degree of the second input drops, and is multiplicative. The derivative of F_n is G_n and its leading coefficient is 1/n (see [Cullinan–Gajek-Leonard, equation (2)](https://math.colgate.edu/~integers/z39/z39.pdf)). Thus for odd square n, the rational discriminant D satisfies
```
P^(n-1) D = n Res(G_n, P F_n),
P^(n-1) D (mod p) = n Res(G_n,H_b)^P.
```
Here n == 1 mod 8, so the discriminant sign is positive and the resultant swap has sign +. Also P^(n-1) is a rational square.

For each distinct monic irreducible h of H_b other than X and X-1, let d_h=deg(h). Take
`T_p = lcm(p, p^(d_h)-1 over these h)`. For **any** root s of n=s^2 with s == 1 mod T_p, the reduction of G_n at a root of h is 1: every nonzero a in its finite field satisfies `a^(p^d_h-1)=1`, and at a != 1, `(a-1)G_n(a)=a^n-1=a-1`. The evaluations at 0 and 1 are 1 and n respectively, including if X-1 occurs with multiplicity m. In particular there are no common residue roots between G_n and H_b, even when H_b is not squarefree. If c=1/b is its leading coefficient then, over F_p,
```
P^(n-1) D = n (c^(n-1) n^m)^P.
```
Thus the normalized unit is nonzero and square, since n is a nonzero square mod p, and Hensel gives D square in Q_p. No upper or lower layer stationarity is needed: even the full derivative has no common root with the reduced scaled harmonic polynomial.

A more general sufficient test uses a possibly different j_h for each h, with `n == p^j_h mod ord(a)` (using p^d_h-1 also suffices). In each h-field the geometric quotient is `(a-1)^(p^j_h-1)`, a nonzero square **in that field**. Its norm to F_p is a square before combining different factors. Keep p not dividing s for a nonzero total unit. This refinement does not imply a convenient simultaneous CRT class for arbitrary choices of j_h.

## Quantifier and size

Let M=2^K and take the open interval (3M/2,7M/4). Partition inside it at every leading-band boundary for the odd primes through a bound Y. For fixed p, the interval intersects at most two intervals of the form [p^e,p^(e+1)); in each there are at most p band boundaries, so there are at most 2Y^2 cuts in all. The longest open cell has length at least M/(4(2Y^2+1)). Assume Y is smaller than 3M/2, so e >= 1 for every selected prime. Each band and T_p is fixed on the cell.

Now `sum_h d_h <= b-1 <= p-2` because the zero root has been omitted and factoring can only decrease the sum when multiplicities are ignored. Therefore `T_p <= p^(1+sum_h d_h) <= p^p`. The common CRT modulus `T=lcm(2,T_p:p<=Y)` consequently satisfies `log T <= log 2 + Y theta(Y) <= log 2 + 4Y^2`. For the elementary bound on theta, each prime in (2^(j-1),2^j] divides the central binomial coefficient at 2^j, which bounds that interval's log sum by 2^j log 2. Sum the dyadic estimates up through the first power of 2 >= Y.

The square root of this open cell has interval length at least `sqrt(M)/(12(2Y^2+1))` (the sum of the two squared endpoints' square roots is less than 3 sqrt(M)). It contains an integer s == 1 mod T whenever that bound exceeds T. With `Y=floor(sqrt(log M)/4)`, T <= 2 M^(1/4), and the length exceeds T for every sufficiently large K. This proves:

**Every sufficiently large strict-Q3 block contains an odd square n at which every odd prime at most floor(sqrt(log M)/4) is locally square.** For fixed finite selections the same construction gives a positive fraction of the odd roots in every sufficiently large block, by counting the progression in the longest cell. This is a lower bound on the height of any odd local witness on those degrees, not a theorem that such a witness always exists. The statement compares with #573's growing range of order log log n (up to iterated-log factors) on a subsequence of blocks; it need not dominate the density of the fixed-bank all-degree blocks from #713. The p=2 place is not used.

## Checks and handoff

```sh
lake env lean Yamamura/Research/AllBandLocalSilence.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py --report /tmp/all-band-imports.json
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 Yamamura/Research/check_all_band_local_silence.py
```

The Lean kernel checks the geometric-sum Frobenius identity, the finite-field period and square consequence, exceptional evaluations, and the normalized-unit square algebra. The rational-discriminant/local-norm link, Hensel step, and interval estimates above are written proofs, not Lean declarations. The exact checker computes the quotient by binary powering without dividing by X-1, tests units by the reduced resultant *with its leading-coefficient correction*, and cross-checks independent literal and rational-discriminant controls. A nonzero nonsquare normalized unit found outside a chosen panel proves the rational discriminant nonsquare for that example but is not assumed to occur in each block.

At K=32768, the checker selects an actual 9865-digit degree n with local squares at every odd prime through 173 (31 selected primes are in bands above one). The next successful witness in the exact ascending outside-panel check is p=191, normalized nonresidue 76. The eight example panels each have a separate exact nonsquare unit outside the panel. Reproduction also checks 196 literal reductions against the compressed path, five directly computed rational discriminants, and 447 factor-field Frobenius controls.

Next obligation: for an already prescribed strict-Q3 odd square from the residual of #796, force an odd-prime witness by its arithmetic, regardless of how many initial odd primes are contact-free squares or how many actual shared-odd collision sites occur outside that range. An initial growing bank cannot by itself discharge that obligation.

The same evaluator also gives an [eight-place angular cube with fixed positive collisions](joint-gap-angular-cube.md), a separate exact experiment with the #858 leading windows.
