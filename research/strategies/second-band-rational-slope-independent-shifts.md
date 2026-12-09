# Infinitely many independent second-band shifted-square characters

Refs #1, #2, #27, #52, #55, #58. Graph node target, exploration.
Primary role: mathematical research; mod-8 nonsquare arithmetic is Lean verified, while gcd/resultant/density arguments are not. Candidate proof, not Lean-checked.
No change to Target, graph or active route.

## 1. Exact local transfer

For each odd prime d, each prime p>=5 and k>=1 put

    q=p^(2k), s=(3q+2d-3)/2, n=s^2,
    C_d=(2^(d^2)+1)/3.

If q>=3(2d-3) then 2q^2<=n<3q^2: s/q lies between
3/2 and 5/3. More generally only the band inequality is needed.
Since q is an odd square, q=1 mod 8, s is an odd integer.
Moreover q-1 is divisible by 2(p-1) (the geometric sum of
2k odd terms is even), so s=d mod (p-1) and n=d^2 mod (p-1).

Write Q=q^2, G_n=F_n'=1+X+...+X^(n-1), and A=Q F_n.
The band and p>=5 imply that Q is the largest p-power <=n.
Over Z_(p), A is integral and its reduction is

    A_bar = H_2(X^Q), H_2(X)=X+X^2/2.

By Frobenius, H_2(X^Q)=H_2(X)^Q in F_p[X].
Multiplicativity of resultants and the fact that Q is a p-power give
Res(G_n,A) = Res(G_n,H_2) mod p. This argument does not
require p∤n or separability. By resultant symmetry, G_n(0)=1
and H_2=(1/2)X(X+2),

    Res(G_n,A) = 2^(-(n-1)) G_n(-2)
               = 2^(-(n-1)) (2^n+1)/3 mod p.

The sign here is positive because n-1 is even. By F_n'=G_n,
lc(F_n)=1/n and n=1 mod 4, D_n=n Q^(-(n-1)) Res(G_n,A).
Both prefactors are rational squares. Thus whenever C_d≠0 mod p,
D_n has the same Q_p square class as C_d, since 2^(n-1) is
also a square and Hensel's lemma lifts a nonzero square unit.
In particular (C_d/p)=-1 proves D_n is not a rational square
and hence proves the desired Galois group for these degrees using
the published alternating containment. The latter is not formalized here.
If C_d=0 mod p, the criterion makes no assertion.

The formula is a second-band specialization of #2/#58, but the
rational slope 3/2 allows arbitrary independent prime shifts in
this band, unlike the integral slope families in #27.

## 2. Arbitrarily many independent classes

For all odd d>=3, C_d is an integer since d^2 is odd, and C_d=3
mod 8 since 2^(d^2)=0 mod 8 and 3 is invertible mod 8. In particular
it is not a rational square.

For distinct odd primes d,l, the exponents d^2,l^2 are coprime
and odd. Let g=gcd(2^(d^2)+1,2^(l^2)+1). It is odd. Bezout
gives integers u,v with ud^2+vl^2=1; u+v is odd.
Modulo g, 2 is a unit and

    2 = (2^(d^2))^u (2^(l^2))^v = (-1)^(u+v) = -1.

Thus g|3 and since both integers are divisible by 3, g=3.
After division by 3, gcd(C_d,C_l)=1. Each C_d is nonsquare
and has a prime of odd valuation which occurs in no other C_l.
Hence any finite collection of their rational square classes is
linearly independent over F_2.

For K distinct odd prime shifts, excluding the finite set dividing
2 product C_d, the K quadratic Dirichlet characters p->(C_d/p)
are independent. Indeed any nonempty product corresponds to the
nonsquare product of the C_d, so is a nonprincipal quadratic character
on units of a common modulus. The sign homomorphism from these
units onto {+1,-1}^K is surjective (a proper subgroup would have a
nontrivial annihilator). Every sign vector has equal-sized fibers.
By PNT in fixed arithmetic progressions every sign vector has exact
relative prime density 2^(-K). In particular the set of primes
certifying at least one of these K towers has density 1-2^(-K).
For each fixed shift d, its tower has witnesses at a density 1/2
of primes, for all k with the band condition.

## 3. Density one of primes certifying infinitely many prime shifts

Let B be the primes p>=5 for which there is no odd prime shift d
such that d∤(p-1) and (C_d/p)=-1. Fix epsilon>0. Choose K so
2^(-K)<epsilon/2, then choose K distinct odd primes d_i so large
that sum_i 1/(d_i-1)<epsilon/2. This is possible with no quantitative
prime theorem. Outside the finite bad prime set, every p in B
either has all K positive signs or satisfies p=1 mod d_i for at
least one i. PNT in fixed APs and a finite union bound yield

    upper relative prime density(B) <= 2^(-K)+sum_i 1/(d_i-1)
                                    < epsilon.

As epsilon was arbitrary, B has relative prime density zero.
This is a finite-union argument, not an invalid countable union
of zero-density sets.

For any p outside B choose one such d. By d prime and d∤(p-1),
gcd(d,p-1)=1. Every odd prime d' in the progression d mod (p-1)
has d'^2=d^2 mod (p-1), so (C_d'/p)=(C_d/p)=-1.
Dirichlet/PNT in AP supplies infinitely many such prime shifts
(in fact relative density 1/phi(p-1) among primes). Each has a
tower witnessed for all sufficiently large k, by section 1.
Therefore a relative density-one set of witness primes certifies
infinitely many distinct prime-shift towers. This is a statement
about primes and constructed degree families, NOT about all square
degrees or even a density-one statement among square degrees.

For each fixed qualifying p,d, infinitely many k also place n in the
hard dyadic third quarter, since
log_2 n = 4k log_2 p + 2 log_2(3/2) + o(1),
and 4 log_2 p is irrational. Equidistribution of irrational rotations
gives limiting proportion log_2(7/6)>0 for 3/2<=n/2^floor(log_2 n)<7/4.

## 4. Counterchecks, limitations and handoff

At p=5 and p=17, ord_p(2) divides 8. Every odd square n is 1 mod 8,
so (2^n+1)/3=1 mod p. No second-band square degree can have a
nonsquare unit witness at either prime. Thus the density-one theorem
cannot be strengthened to every odd prime. In particular it supplies
no pointwise coverage of arbitrary odd square degrees; the remaining
problem is to select a prime and a suitable band for each prescribed n,
rather than construct n after p. The local obstruction of #52 and the
non-square-kernel estimates of #34 remain relevant.

Exact bounded replay (V8, same source as committed, no floating-point
approximation in modular arithmetic; Number products below 10^9):
node Yamamura/Research/second_band_rational_slope.js

- Ten prime shifts 3..31; 45 pairwise gcd checks and 10 mod-8 checks.
- 129 independent Euclidean resultants computed from the full normalized
  polynomial coefficients (n=5..149, n=1 mod4, p=5..73 with the band
  condition, plus four actual rational-slope degrees at p=5,7).
  Four ramified and four singular controls. All agreed.
- 49,066 tower comparisons over primes 5..10000, k=1,2,3,8, shifts
  3..31 and valid bands; 24,112 negative and 32 zero residues.
- Among 1,227 primes 5..10000, four had no witness in the finite ten-shift
  set. No asymptotic inference is made from this finite count.
- Explicit p=5,17 negative controls.

Lean/lake/elan unavailable in the container; git ls-remote failed with
"Could not resolve host: github.com". Lean, cache, standard unit tests and
verify.py NOT RUN. The mod-8 residue obstruction and integer nonsquareness of `(2^m+1)/3` are kernel-compiled in `Yamamura.Research.SecondBandRationalSlope`. First remaining formal goal: prove
gcd(2^(d^2)+1,2^(l^2)+1)=3 for distinct odd primes via Bezout
in ZMod g (or the standard odd-exponent gcd formula), then derive
squareclass independence and connect the band resultant lemma to
the fixed truncatedLog. Formal PNT in AP and Hensel/resultant
connections are outstanding obligations, not axioms asserted here.

Next commands on the Lean-equipped checkout:
    node Yamamura/Research/second_band_rational_slope.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No complete proof or refutation. No claim of literature priority.
