# An unconditional growing gap for fully split witness locators

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7648718650).
Target/exploration; no change to the target, proof graph, route or verifier.
Related #283, #611, #735 and #739.

## Statement and meaning

Given any finite set S of primes, there is a constant c>0 and
infinitely many primes q with n=q² in strict Q3 such that

* both actual cyclotomic packets are units at S and have
  independent rational squareclasses;
* the full discriminant has an odd rational valuation;
* there is **no rational prime p congruent to +1 or −1
  modulo q² in n < p ≤ c n log q**.

Thus no pointwise strategy demanding a fully split witness
(or even a prime split in the maximal real top field) within
a fixed multiple of the degree can work. The gap is present
even on degrees with independently certified full odd
rational support. It does not claim that all their odd
witnesses exceed c n log q: non-fully-split primes are not
excluded by this sieve. The result is not a refutation of
Yamamura and does not select a witness for every prescribed q.

## Small-modulus CRT covering

First fix the auxiliary prespecified conditions from the
two-row case of #739. Thus there is a fixed reduced progression
q≡u mod A and a fixed-width, relatively dense set of log
windows for q such that q² is strict Q3, all primes in S are
in Band 1, and two fixed Band-2 auxiliary primes realize
the two identity packet-sign rows. These moduli and windows
are independent of the gap parameter K. In particular one
may take A even and u odd.

For a positive integer K, we cover all numbers k q²±1
with even 2≤k≤K. Odd k are even numbers and already
composite in this range for large q. At every prime
l≤K+1 not dividing A impose q≡1 mod l. If k±1 has
one such prime divisor, then l divides k q²±1. Its
quotient is >1 for large q. The only remaining pairs
(k,±) are those where k±1 is smooth over the fixed
prime divisors of A, including k−1=1. There are
O_A((log K)^t) such pairs for fixed t=omega(A), by
counting the exponent tuples. In particular the large
majority of multipliers do not need separate moduli.

For every exceptional pair choose a *distinct* odd prime
l>K+1, l>A, with l≡1 mod 4k. Here is a uniform size
construction. Choose two distinct primes B_1,B_2 larger
than 2K+A and O_A(K) for large K (Bertrand). Impose
l≡1 mod lcm(4k,A,B_1), and a different nonzero residue
modulo B_2 for each exceptional pair. B_2 is coprime to
the other modulus; the residue conditions are reduced.
The ordinary polynomial form of
[Linnik's theorem](https://arxiv.org/abs/0906.2749)
then supplies each l of size K^O_A(1), and the residues
modulo B_2 force distinctness. The condition at B_1
forces l>K+1. By quadratic reciprocity both +k and −k
are squares in F_l^*: use l≡1 mod4 and each odd prime
divisor of k, and l≡1 mod8 when k is even. Thus one can
impose a nonzero root q²≡∓1/k mod l.

All conditions are compatible with the fixed progression
modulo A. The combined modulus M_K has

    log M_K = O_A(K) + O_A((log K)^(t+1)) = O_A(K),

using the elementary Chebyshev bound on the small-prime
product and the polynomial bound for the exceptional primes.
Every residue is reduced, including the newly selected roots.
For any sufficiently large q in this progression, the
desired k q²±1 are composite (and the multiplier of a
prime >q² in either congruence class must be ≤K to lie
through Kq²).

## Place the covering progression in a rank-two window

One can use Siegel–Walfisz by taking q doubly exponential
in K, giving a gap of order n log log q. For the stronger
logarithmic gap stated above use the relative-error
[Thorner–Zaman prime number theorem, Theorem 1.1 (v2)](https://arxiv.org/abs/2108.10878).
Its consequence here is: for any fixed ratio 1−eta in
(0,1), if x is sufficiently large and a modulus Q is at
most x^delta for a sufficiently small absolute delta>0,
every reduced class has a prime in ((1−eta)x,x].

To see this consequence, take h=eta x and a fixed small
epsilon in that theorem. Its parameter lambda satisfies
lambda >> Q^(-1/2) even with an exceptional zero, by
(1.2) at epsilon=1/2 and (1.7). Thus lambda h/phi(Q)
>>_eta x^(1−3 delta/2), eventually beyond the required
theta+epsilon, since theta≤32/37. The relative error
is bounded in absolute value by a fixed multiple of
exp(−c_1/(2 delta)) for large x; choose delta small enough
for this to be <1/2. This argument retains, rather than
discards, the exceptional term.

The fixed #739 windows provide a fixed-ratio interval
for q within bounded distance of CK on the logarithmic
scale, for each large K. Choose C large enough that
M_K≤x^delta at the upper endpoint x of this window; then
the preceding uniform result supplies the prime q in
the containing progression. Its log is CK+O(1), so
K≳ log q as required. The two Band-2 identity rows in
that window ensure true rank two for the actual packets.
Since the all-even-total subspace has dimension one,
at least one rational prime really is odd in their
product. The covering sieve and real-window selections
act on the same degrees, not on unrelated examples.
No hypothesis about independent reciprocal logarithms
or GRH is used.

## Exact controls

* At q=12203589777158577512683 the exact CRT construction
  rules out both ± classes through 10 q², both actual
  Band-2 sign rows print the two independent packet
  characters, and primes through 7 are in Band 1.
  Primality is certified by a fully factored Lucas
  certificate, not a probable-prime predicate.
* At the separate actual q=7307 anchor the first + split
  prime has multiplier 102 and the first − real-split
  prime has multiplier 20. This example is a local check
  of the phenomenon, not the quantitative proof.

    python3 Yamamura/Research/check_growing_split_window_barrier.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean checks the divisibility covering congruences; prime
distribution, rank and number-field identities remain
written proofs and exact controls. Next: for a prescribed
degree, use genuinely actual torsion contact constraints
at large split primes or a full odd witness not requiring
that narrow progression.
