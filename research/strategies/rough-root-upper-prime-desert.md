# In every large Q3 block, a logarithmic exclusion for low-order upper probes

Refs #1, #573/#574/#576/#612 (small **absolute**-prime
obstructions), #623/#625/#652/#660 (relative-degree cuts),
and #663 (actual fully split upper witnesses). Exploration
and selector obstruction, not a counterexample to the
conjecture and not a bound on all nonsquare-unit witnesses.

## Pointwise claim and quantitative consequence

For an odd prime q put n=q². If p≠q is prime write
f₀(p)=ord_q(p). Write G_p=F_n for p>n, and G_p=p^e F_n
for p≤n, e=floor(log_p n). By an upper singularity we
mean a zero of G_p modulo p at primitive order q².
The chosen normalizations make G_p p-integral and give
exactly the possible positive normalized valuations of
the upper packet.

There are an effective absolute c>0 and, in each
sufficiently large strict dyadic Q3 block, a prime q
≡23 mod24 with integer K≥c log q and the following
properties:

1. q−1 has 2-adic valuation 1 and no odd prime factor
   ≤K+1. Thus f₀≤K+1 means f₀=1 or 2.
2. No prime p≤Kq is congruent to ±1 mod q.
   No prime p≤Kn is congruent to ±1 mod n.
3. Consequently for **every** tame p≤Kn with f₀(p)≤K+1,
   the actual upper packet is a p-unit. In the
   below-degree range n/(K+2)<p≤n the upper packet
   is a p-unit without any order assumption.
   There cannot even be a lower order-1/2 probe up
   through Kq.

The roots can be chosen to satisfy *simultaneously* that
the actual full discriminant is locally square at every
prime up to c' sqrt(log q). More quantitatively, for every
fixed ε>0 the two positive constants can be chosen so that
there are ≫_ε T^(1−ε)/log T such prime roots in each
sufficiently large Q3 block of root scale T. The constants
can shrink with ε.

In particular an above-degree upper witness of positive
valuation requiring bounded residue order (including
fully split and order two), searched only up to a fixed
multiple of n, cannot be universal. The forbidden
multiplicative range actually grows like log q.
This does **not** rule out higher-order upper witnesses,
a lower odd valuation, or a nonsquare unit. Unlike the
small-prime square-desert results, the conclusion
concerns a specified Frobenius sector far *above* the
degree, not full local squareness.

## CRT mask and both genuinely missing guards

Let K≥8, M₀=lcm(1,...,K+1). Enforce q≡−1 mod M₀.
For even k with 2≤k≤K the following are immediate:

    k+1 | k q²+1,             k−1 | k q²−1,
    k−1 | k q+1,              k+1 | k q−1.

These use q²≡1 and q≡−1 modulo all divisors in question.
When q exceeds all the small guard primes the divisors
are proper; the only useless expressions are k−1 at
k=2 in the second and third slots. Choose distinct
odd primes ℓ₁,ℓ₂>K+1 of size O(K), with ℓ₁≡1 mod8.
At ℓ₁ require 2q²≡1, possible since 2 is a quadratic
residue there. At ℓ₂ require 2q≡−1. These two nonzero
residues enforce proper divisors of 2q²−1 and 2q+1.
Thus the three CRT conditions form one reduced residue
class a mod M=M₀ℓ₁ℓ₂. A prime p in either signed residue
class modulo q or q² has the indicated form, with k
even and positive (even boundary candidates and p=1
cannot be primes). The mask covers every such prime up
to the asserted bounds. The existence of ℓ₁,ℓ₂ in
disjoint fixed-proportion intervals follows from the
fixed-modulus prime number theorem; one can take,
eventually, (K+1,2(K+1)) for ℓ₁ and
(2(K+1),4(K+1)) for ℓ₂.

For roughness, q−1≡−2 modulo each odd ℓ≤K+1 and
q−1≡2 mod4. These elementary conditions, not a
safe-prime assumption, make every divisor of q−1
other than 1 or 2 at least K+2.

## Find such a prime in every sufficiently large block

Use the effective AP interval theorem of Jesse Thorner
and Asif Zaman, *Refinements to the prime number theorem
for arithmetic progressions*, Theorem 1.1 and (1.7),
https://arxiv.org/abs/2108.10878.

Here is the precise consequence used. In any interval
(X−h,X] with fixed positive h/X, for every reduced
class of modulus M≤X^δ a prime exists for all sufficiently
large X, provided δ>0 is chosen sufficiently small.
Indeed the theorem's possible exceptional correction
λ has the effective lower bound ≫M^(−1/2), by (1.7)
and the effective real-zero bound there. Thus
λh/φ(M) ≫ X M^(−3/2), exceeding X^(32/37+ε) for
some fixed ε>0 if δ is small enough. The relative
error in Theorem 1.1 is then at most
Oε(exp(−cε/(δ+o(1)))); decreasing δ further bounds
its absolute size by 1/2. This application neither
assumes GRH nor discards the exceptional-zero case.

The elementary Chebyshev bound log M₀=O(K) follows
by dyadic summation of
ψ(2m)−ψ(m)≤log binomial(2m,m)≤2m log 2.
Multiplying by the two O(K)-size guards preserves
M≤exp(C K) for an absolute C. Choose
K=floor(δ log X/(2C)). Then M≤X^δ and K≍log X.
Inside each sufficiently large strict Q3 block,
the interval of allowable prime roots q contains a
fixed-proportion interval (X−h,X] with
X≍2^(j/2), so apply the preceding effective AP
consequence. This constructs at least one such q in
**each** block, not just a subsequence. Our theorem
does not specify an explicit threshold or best c.
A qualitative version for every fixed K follows
already from the fixed-modulus prime number theorem.

## Intersect the near-degree mask with a growing angular desert

The same construction can impose the small **absolute**
prime condition of #612, rather than merely comparing
two unrelated examples. Take Y=floor(c' sqrt(log T)).
Each odd p≤Y contributes O(p) root-space cut points
fixing e=floor(log_p n) and b=floor(n/p^e): a Q3 block
crosses at most one power of p and within a power interval
there are at most p digit transitions. Select a common cell
of width ≫T/Y². For the actual leading h_b in this cell
adjoin to the modulus p, p−1 and p^d−1 for every distinct
nonzero irreducible factor of h_b of degree d. The sum of
these d is at most b−1<p, so the logarithm of the new
period modulus is O(Y²), by Chebyshev's prime-sum estimate.
Call this modulus M₁. Use q≡−1 modulo lcm(M₀,M₁).
The two guards must not divide this larger modulus:
choose them in disjoint intervals (AK,2AK),(2AK,4AK),
with A a sufficiently large fixed constant. The prime
logarithmic mass, for ℓ₁ in the fixed class 1 mod8 and
unrestricted for ℓ₂, exceeds log lcm(M₀,M₁) when A is
large, by the fixed-modulus PNT. The same reduced CRT
assignment therefore goes through.

For q in this class, n=q²≡1 modulo every adjoined
period. At every root of each h_b the geometric sum
S_n=1, including the root 0 and the possible root 1
(the latter uses n≡1 mod p). The normalized resultant
is b^(1−n)=1 in F_p, using p−1 | n−1. The scale
p^{e(n−1)} is square, so the full discriminant is
locally square at these odd p. At 2 use the Q3 unit
calculation in #612, independent of the added CRT class.

Take K=floor(c₀ log T), Y=floor(c' sqrt(log T)),
with c₀,c' small enough that the final modulus is
≤T^δ. In the selected cell the endpoint satisfies
X≍T and h≫X/Y². Theorem 1.1 still applies: the
log(X/h) contribution is o(log X), and the main term
is ≫X/(Y²M^{3/2}), exceeding X^(32/37+slack) with
small δ. Taking smaller δ for desired ε absorbs
M^{3/2}Y² into T^ε. The weighted count thus gives
the claimed number of prime roots satisfying both
obstructions **at once**. This does not assert that
their other local classes, or their rational
discriminants, are square.

## A second regime: polynomially growing forbidden Frobenius order

There is a tradeoff between the two cutoffs. For every fixed
0<η<1/4, another family in every sufficiently large Q3 block
can be chosen with

* K ≍ log log T, the same four CRT masks through Kq and Kn,
  and all angular witnesses absent at absolute primes
  ≤c sqrt(log log T);
* the odd part of q−1 has **no** prime factor ≤T^η.
  In particular no actual upper singular p≤Kn can have
  f₀(p)≤T^η, and the upper packet is a unit at every tame
  n/T^η<p≤n regardless of order.

This uses the [Bombieri–Vinogradov theorem, Bombieri's
large-sieve proof](https://doi.org/10.1112/S0025579300005313)
and the [dimension-one lower Rosser–Iwaniec
sieve](https://doi.org/10.4064/aa-36-2-171-202). We give the
sieving sequence and error budget explicitly; no assertion of
infinitely many safe primes is used.

Use the common cell above with Y≪sqrt(log log T) and
K≍log log T. Then M≤(log T)^A for a fixed A and the cell has
length h≫T/Y². Its CRT residue a avoids 1 modulo every
odd prime dividing M: this is automatic for the −1 class
on the base and period modulus, and neither auxiliary
guard can have value q=1 modulo its own odd guard prime
(the second guard is greater than 3).

For prime roots q in the cell and in the reduced class a
mod M, sieve the sequence (q−1)/2 by odd ℓ≤z=T^η not
dividing M. For squarefree d composed of these primes,
the condition d | (q−1)/2 adds exactly the reduced class
q≡1 mod d, since d is odd. CRT gives one class modulo Md.
Thus the expected main term for each d is
(∫_cell dt/log t)/(φ(M)φ(d)), and the local density
on sieve primes is 1/(ℓ−1). On any interval of sieve
primes the dimension-one bound follows from Mertens's
product, since ∏_{ℓ≥3}(1−1/(ℓ−1))/(1−1/ℓ)
converges absolutely to a positive constant;
more precisely, its tail from w is 1+O(1/w).
Omitting primes dividing M only decreases the
dimension-bound product of reciprocals. The survivor
product itself remains ≫1/log z uniformly.

Take D=T^β for 2η<β<1/2. For d≤D the moduli Md are
distinct and at most the Bombieri–Vinogradov level.
Applying that theorem at both endpoints gives total
absolute error O_B(T/(log T)^B) for any fixed B:
the relevant single residue class for each distinct
modulus is bounded by the theorem's maximum.
The lower sieve with s=β/η>2 has positive main
coefficient, supported on d≤D with weights bounded
by 1. Hence the number of surviving prime roots is
≫ h/(φ(M)log T log z), because taking B large
makes the total error smaller. This is
≫T/(log T)^{A+3}. Odd primes dividing M were
already avoided, and v₂(q−1)=1. Thus every surviving
root has the stated polynomial roughness, and the
same order argument proves the actual upper cut.
The two variants should not be conflated: the first
gives K≍log T with an order cutoff of K+1; the sieve
gives a polynomial order cutoff with K≍log log T.

## Link to actual upper singularity

At p≠q the order mod q² is f₀ or q f₀. A jump implies
that an order-q² root x has relative degree q over
y=x^q. Below the degree, the reduction of G_p is
h_b(X)^(p^e), where h_b=Σ_{j=1}^b X^j/j,
b=floor(n/p^e)<p≤p^e. Hence b²<n, so b<q, and
the relative degree excludes a zero.

Above the degree, this same no-jump restriction is
#623/#660; here is a self-contained prime-square
proof. If G_p(x)=0, all coefficients of the
remainder modulo X^q−y would vanish. For i=1,...,q−1
the coefficients are Σ_{j=0}^{q−1} y^j/(i+qj).
After multiplying by the common denominator
D(T)=Π_j(T+qj) the numerator has degree ≤q−2
because Σ y^j=0. Its vanishing at all i=1,...,q−1
forces it to vanish identically. But its value
at T=0 is Π_{j=1}^{q−1} qj≠0 mod p, contradiction.
Thus a singularity requires no jump at any tame
prime.

If a singular p≤Kn had f₀≤K+1, no jump would give
order 1 or 2 modulo q², i.e. p≡±1 mod n; CRT
excluded that. For n/(K+2)<p≤n, b≤K+1.
The minimal polynomial of a nonzero singular x
divides h_b(X)/X, so its absolute degree is at most
b−1≤K, again excluded. This argument actually
inspects the normalized shape of the actual
polynomial, not just the list of probe primes.

## Exact replay and next obstruction

    python3 Yamamura/Research/check_rough_root_desert.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The Python replay gives six strict-Q3 prime roots
with K=8 up to 28, exact CRT/prime/quarter checks
and 216 proper-divisor certificates. Two joint
certificates add 48 masks and seven exact normalized
small-prime resultants equal to 1. Both joint
examples also have all odd factors of q−1 greater than
q^(1/6), checked by exact factorization. Two actual
unguarded arithmetic primes show why dropping
either k=2 guard is wrong. Lean checks the
divisor algebra, compositeness and rough-order
implication; the progression theorem, CRT
construction and cyclotomic linkage are prose.

First remaining obligation: find a pointwise witness
outside the removed low-order sector or certify a
nonsquare angular class even when the upper packet
is a unit. The obstruction does not show that
discarding low-order searches by itself proves any
global nonsquareness.
