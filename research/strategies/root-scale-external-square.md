# Root-scale external witness at a prime-square degree

Refs #1, #250, #331, #343 and #345. This is an exact finite experiment
for a new candidate search region, not a proof of universal existence
or an inventory of previously proved degrees.

Let q be an odd prime, n=q², and q<p<2q a prime. Put
m=floor(n/p) and H_m=∑_{j=1}^m X^j/j in F_p[X]. Since p²>n,
multiplying F_n by p clears all p-denominators; its reduction is
H_m(X^p)=H_m(X)^p. Also p does not divide n. Let
G_N=1+X+⋯+X^(N−1). The derivative relation gives

    disc(F_n) = n * p^(-(n−1)) * Res(G_n,pF_n).

The sign is positive because n≡1 mod 4. The scalar n p^(-(n−1))
is a nonzero rational square. Thus a nonzero quadratic nonresidue
of Res(G_n,H_m) certifies an actual local nonsquare, and hence
the rational discriminant is nonsquare. A zero residue is inconclusive
for this particular test. For factorwise signs use
G_n=Φ_q Φ_(q²), G_q=Φ_q, and divide the total residue by the
lower residue when that is a unit. These are residues of the actual
critical norm factors: replacing pF_n by L F_n for an integer LCM L
only multiplies each factor by the even power (L/p)^φ(d), a unit square.

## Fast independent remainder computations

No polynomial of degree n is constructed for a large example.
Compute X^N mod (X−1)H_m, subtract 1, and divide exactly by X−1.
The quotient is G_N mod H_m even if H_m(1)=0. Alternatively, when
H_m(1) is nonzero, compute X^N mod H_m and multiply X^N−1 by
the inverse of X−1, namely −((H_m−H_m(1))/(X−1))/H_m(1).
A Euclidean resultant step accounts for the leading coefficient of
H_m and the removed degree. Its initial symmetry sign is +1 since
N−1 is even. The code verifies these independent geometry
remainders give the same total and lower resultants, and for small
cases cross-checks directly without modular exponentiation.

## Observed finite scope

- For the 33 hard-quarter odd prime roots q≤700, every q except
  7 has a nonzero unit nonresidue at some prime q<p<2q. For q=7,
  the two primes are 11 and 13, with residues 5 and 1 respectively,
  both squares. This **refutes** the unrestricted unit-residue
  auxiliary claim for the interval. It says nothing against the
  Yamamura conjecture or the version with a large-degree threshold.
- At the hard degree 7103²=50,452,609, beyond the finite root prefix
  in #250, take p=7109 and m=7097. The actual total residue is 902;
  the lower and upper residues are 6221 and 2865, respectively.
  Their Euler powers are −1, −1, and +1 for total, lower and upper.
  This is a pointwise, external-prime certificate, not a universal
  distribution theorem or a result about which other methods prove
  this particular degree.

Reproduction (exact mod-p arithmetic; no floating point):

~~~sh
g++ -O3 -std=c++17 Yamamura/Research/check_external_prime_square.cpp -o /tmp/y-external
/tmp/y-external
~~~

Next obstruction: prove a witness theorem with q varying in the
hard quarter, or find larger exceptions in this root-scale window.
The test involves a degree roughly q harmonic resultant with varying
coefficients and modulus; a fixed-polynomial quadratic-character
estimate does not supply that statement. A useful formalization is
the degree-O(q) geometric remainder and resultant identity before
building a resumable verified certificate checker. Lean 4.36.0 now contains `Yamamura.Research.RootScaleExternalWitness`:
kernel-reduced exact square degree, external-prime interval, harmonic-band
quotient, hard-quarter inequalities, Euler certificates for the total/lower/upper
residues, and the exact `q=7` small exception residues. The geometric remainder,
resultant identity, independent finite census, and witness theorem remain
unformalized. Local verification: PASS exact C++ replay (28 direct small resultant
cross-checks; 33 hard prime roots; only exception q=7; q=7103 certificate);
PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json`
passed (4196 build jobs plus kernel replay and audit). This PR does not modify the target, graph or route.

## Lean modular remainder input

`Yamamura.Research.ModularRemainderInput` kernel-checks the next formal goal inputs: the Euclidean conductor decomposition `n = p·⌊n/p⌋ + n mod p`, remainder bounding, the checked remainder identity `eval x (P mod Q) = eval x P` at roots of `Q` (the modular remainder route avoiding degree-`n` construction), remainder gcd-descent, and the root-scale window `q < p < 2q`. Registered as graph node `modular-remainder-input`. The geometric resultant reduction, norm residue certificates 902/6221/2865, and bounded certificate assembly remain unformalized.
