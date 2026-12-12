# Every ramified prime can fail, even conductor by conductor

Refs #1 (scope comment 7565232635), #331, #407, #481.
Auxiliary obstruction to a selector; not a Yamamura counterexample.

## Statement

Fix any odd square N>=1, any positive integer a and any finite set
S of odd primes. There are infinitely many primes r>N such that
n=N r^(2a) is in the third dyadic quarter and the following holds:
for **every** d>1 dividing n and **every odd** p in S or dividing n,
the actual rational cyclotomic factor

    R_d(n)=N_{Q(zeta_d)/Q}(L_n F_n(zeta_d)), L_n=lcm(1,...,n),

is a nonzero square in Q_p. In particular none of the primes
dividing n can witness nonsquareness of the discriminant, even if
the algorithm can inspect all individual conductor factors. This
extends fixed-pool escape by including the new ramified prime r,
which is not fixed beforehand, and works for arbitrary prescribed
old square factors. Induction gives examples with arbitrarily many
distinct prime divisors, each time keeping any finite S fixed.

## Step 1: chosen old primes all in the first band

Let P_0 be the union of S and the prime divisors of N. There are
arbitrarily large real t with t/log p arbitrarily close to integers
simultaneously for p in P_0 and p=2: use differences between two
arbitrarily far indices in the same cell of a finite partition of
the torus, for the sequence of integer multiples of
(1/log p)_p. No rational-independence assumption occurs.

Take log n in a sufficiently small fixed-width interval about
t+log(13/8); choose recurrence tolerances smaller than the
remaining margins in every coordinate. At 2 this gives
3/2 < n/2^k < 7/4. At every p in P_0 it gives
p^e < n < 2p^e for the nearest recurrence power p^e.
Since 0<log(13/8)<log 2, the margins are uniform for the fixed
P_0. The corresponding intervals for r via
log n=log N+2a log r have endpoints with a fixed ratio >1.
The classical fixed-modulus prime number theorem in progressions
puts a prime r in any chosen fixed reduced progression in every
sufficiently large such interval. The progression is chosen below,
and none of its moduli depend on t.

At an old or auxiliary odd prime p, p^e F_n(X) reduces to the
single monomial X^(p^e). This gives a unit in every conductor,
even if p divides that conductor. Its rational norm is 1 mod p:
one can take the resultant with the monic Phi_d, whose constant
coefficient is 1 for d>1 odd. The omitted scalar (L_n/p^e) has
even norm exponent phi(d) and does not affect squareclass.
Thus R_d(n) is a square in Q_p at all these primes.

## Step 2: the moving ramified prime, factor by factor

Write H_N(X)=sum_(k=1..N) X^k/k (zero constant term).
For d_0|N put B_(d_0)=Res(Phi_(d_0),H_N), also using Phi_1=X-1.
Each is nonzero: for z^N=1,
H_N(z)/z = integral_0^1 (1-x^N)/(1-zx) dx has positive real
part, including at z=1 by continuity. Fix a congruence class
r=1 mod M where M contains 8 and every odd prime dividing
the numerator or denominator of any B_(d_0).
By quadratic reciprocity all B_(d_0) are unit squares mod r
for sufficiently large primes in the class (for d_0=1 only
the unit condition is needed). Equivalently one may use
complete splitting in the fixed multiquadratic field of
these rational squareclasses.

Now r>N and e_r=2a. Exactly,

    r^(2a) F_n(X) = H_N(X)^(r^(2a)) mod r,
    Phi_(d_0 r^j)(X) = Phi_(d_0)(X)^(phi(r^j)) mod r

for 0<=j<=2a, using phi(1)=1. The cyclotomic formula follows
from the quotient of consecutive substitutions at j>=1 and
Frobenius; it includes d_0=1. Thus the rational norm of the
scaled critical factor reduces to B_(d_0)^(r^(2a) phi(r^j)).
For j=0 it is a nonzero square by the chosen congruence;
for j>=1 the exponent is even and the base is a unit.
The denominator normalization again has even norm exponent.
Hensel gives the claimed squares at r.

Finally, for odd square n, the sign and n multiplier in the
resultant formula of the rational discriminant are squares,
and the scale L_n^(n-1) is a square. So the individual local
square statements do yield local squareness of the actual
discriminant at every claimed p. Nothing here asserts that a
prime outside this set cannot provide a witness.

## Exact finite replay

`node Yamamura/Research/check_all_ramified_witness_escape.js`
checks 48 full resultant reductions against the short cofactor
formula (including d_0=1 and repeated wild conductors). It finds
explicit r=157,2381,4027,2897,5413 for seeds N=1,9,25,49,225,
respectively, at a=1 and the stated finite pools. In particular
n=225*5413^2=6592628025 has three ramified primes 3,5,5413
and every conductor factor is nonzero square at all three.
The finite checks do not certify that degree's global squareclass.
Lean, Mathlib cache, repository tests and verifier NOT RUN.
First formalization goal: the finite-field cyclotomic factor
reduction and its resultant identity, separate from recurrence
and the fixed-modulus prime number theorem.

## Lean verification status

`Yamamura.Research.RamifiedWitnessEscape` compiles under Lean 4.36 and is kernel-checked: factorwise square propagation through products and even-multiplicity collapse `x^(2k) = (x^k)^2` — the stated first formalization inputs for the factorwise Frobenius reduction, plus exact seed scale arithmetic. Registered as graph node `ramified-witness-escape-input`. Homogeneous logarithmic recurrence, the fixed-modulus prime number theorem in arithmetic progressions, and resultant bridges remain unformalized.
