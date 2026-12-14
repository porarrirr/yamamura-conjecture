# A fourth surviving primitive valuation beyond one million

This supplements the four-edge cycle on the actual n=9·257^(2e),
e=4795268737191936, for #871. The positive result here does not use
the independent Band-2 witness at 7. The example is not residual.

**Claim.** The complete conductor product W at this degree has
valuation exactly one at 103, 181 and 271. There is also a prime
r>1,000,000 with r=1 mod 3 and ord_257(r)=256 whose valuation in W
is odd. All four give odd rational discriminant valuations. The
fourth prime is not identified. The claim holds on an infinite
strict-Q3 family preserving the displayed cycle.

**Finite filter.** Put q=257, U=W_3 and V=W_9. All factors W_d
are strictly positive, since conjugate nonreal roots pair and
reduction at 2 gives a unit monomial. Thus no sign is lost in
taking the prime factorization or the Jacobi symbols. All W_d
are q-adic units: after removing a unit scalar the leading polynomial
is H_9(X)^(q^(2e)); 2520 H_9(1)=190 mod q, and its two primitive
resultants using 2520 H_9 are 148,45 mod q. Both are nonresidues.
Every q-bearing conductor reduces to an even power of a conductor
1,3 or 9; hence W has symbol +1 at q.

At any r≠q with negative symbol (r/q), the multiplicative order
of r modulo q is 256. Every q-bearing factor is an absolute norm
from a field containing Q(zeta_q). Its r-valuation is divisible
by 256, via the norm tower and the unramified residue degree 256
in Q(zeta_q). This remains true at r=3 despite possible additional
ramification upstairs. Therefore odd valuation at such an r in
the full product is equivalent to odd valuation in UV. The prime
2 is absent, and 3 is absent by the ternary monomial. At r≠3 congruent to 2 mod3, both U and V
are norms from Q(zeta_3) and have even r-valuation. It suffices
to sieve the primes r≡1 mod3 with negative q-symbol.

**Three positive witnesses.** For the following p let
k=floor(log_p n), m=floor(n/p^(k-1)) and b=floor(m/p).
The only critical contacts have order 3:

|p|k|m|b|root z|p^k F_n(Teich(z))/p mod p|
|---:|---:|---:|---:|---:|---:|
|103|11482574768783468|430|4|46|90|
|181|10237309326198902|27185|150|132|18|
|271|9499731055693321|19751|72|242|6|

Indeed H_b has precisely the stated simple-support intersection
with Phi_3 and none with Phi_9. An n-th root of order divisible
by 257 has field degree at least 256, greater than b. Thus the
three unit entries prove valuation one in W, and each prime is
a nonresidue mod 257. The leading positions are checked with
rational logarithm intervals and the Teichmüller digits with the
same two-digit formula as in the cycle note.

**Fourth witness.** Since W/(103·181·271) is a positive integer
with negative 257-symbol, some prime r dividing it to odd order
is a nonresidue mod 257. None of the three removed primes remains.
By the filter, r must divide UV to odd order. For r≤10^6 in the
indicated progression with negative 257-symbol the two contacts
of orders 3 and 9 are tested directly: reduce H_b modulo X^9−1
and take gcds with Phi_3 and Phi_9. Here r∤n; Frobenius in
H_b(X)^(r^k) preserves its zero set. There are exactly 19,720
candidate primes and 735,117,509 harmonic summands. Only the
three listed primes and 19 have any contact. At 19 the two
q-free valuations are 3 and 1, whose sum is even. Thus r>10^6.
The full discriminant factor n L_n^(1−n) is a rational square.

**Why the finite checks repeat.** Add the finitely many leading
bands in this sieve and the three depth-one prefixes to the
strict windows of the cycle proof. All windows are interior:
these auxiliary primes do not divide n and every boundary would
require divisibility by a positive power of the respective prime.
Use the same finite period for the large-index field reductions
as in the cycle proof, and simultaneous returns on the enlarged
finite torus. The three odd valuations and the fourth existential
cut then persist. This asserts neither the same fourth prime nor
a pointwise criterion for all e.

**Reproducibility.** Python 3.12.16 with python-flint 0.9.0
(FLINT 3.6.0), g++ C++17; no floating-point decisions. For each
panel prime the 190-bit Arb interval must certify a unique
integer floor twice; verification aborts on ambiguity. Each of
the nine coefficient sums uses a numerator/denominator recurrence
followed by Fermat inversion, with initial denominator 1 and
no multiple of p encountered. Compare all sums for p≤15,000
against direct termwise inversion. The C++ subprocess has a
120-second timeout and its output size and prime order are checked.
The same optimized checks need not be used to trust the theorem:
the replay is a finite integer and certified-real computation,
not a kernel-checked Lean theorem.

    g++ -O3 -std=c++17 yam-871-fold.cpp -o /tmp/yam-871-fold
    python3 -B yam-871-million.py /tmp/yam-871-fold
