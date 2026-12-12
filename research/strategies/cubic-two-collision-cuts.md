# Two exact collision cuts isolate a rational odd prime above 656 billion

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7654358780).
Refs #81 (cubic stationary norm), #697/#805/#808 (collision
carriers), and [#812](https://github.com/porarrirr/yamamura-conjecture/pull/812)
(the forced top ideal prime at 6561). Target/exploration.
No target, Result, graph, toolchain, workflow or verifier change.

**Result at the actual degree 6561.** The entire top packet is
disjoint from all lower packets and no rational prime can hit
two distinct top roots. In particular the additional top ideal
prime forced in #812 is a genuine odd *rational* discriminant
valuation. Further, there is such a prime
(p>656{,}100{,}000{,}001), (p\equiv1\pmod{6561}).
Its identity is not determined. This is a concrete
noncancellation theorem at a prescribed degree, not a proof
at arbitrary odd squares.

## Two collision cuts and an isolated cofactor

For odd n set A=L_n F_n and for a conductor d>1 dividing n set
P_d(T)=Res(Phi_d,A+T), W_d=P_d(0), J_d=[T]P_d(T).
These are exact integers. Away from primes dividing d,
Phi_d is separable modulo p, so the order of vanishing of
P_d(T) at T=0 over the residue field is exactly the number
of distinct geometric roots where A vanishes. Indeed each such
root contributes T, and the other factors have nonzero constant
term. In particular the primes for at least two contacts
in this same packet divide gcd(W_d,J_d); a prime shared with
another packet divides gcd(W_d,product_(c≠d) W_c).

Thus for a pure-prime degree n=q^a, if these two gcds equal 1
for the top packet d=n, every prime of W_d has exactly one
geometric contact, and that contact is confined to this packet.
A unique contact is Frobenius-fixed, so a primitive d-th
root lies in F_p and p=1 mod d. The degree prime q never divides
the norm since the actual cleared weight is a unit monomial mod q.
More generally strip the prime support of both gcds and of n from
W_d, with all powers. Every remaining prime has the same isolation
and splitting property. This is a sufficient private-witness
extraction, not a claim that all rational odd valuations are
private. For an odd square n the discriminant differs from
product_(d>1) W_d by the square n L_n^(1-n).

For a bound B take P to be the product of all primes p<=B
with p=1 mod d. A single gcd against P gives all small possible
primes in the isolated cofactor. Remove their full powers.
If the remaining integer is nonsquare, some prime p>B has odd
exponent; at that p the removed factors and other conductors
contribute nothing. No large norm factorization or candidate
evaluation of F_n at millions of primes is required. The sieve
on t with p=2dt+1 starts crossing out at p>=ell^2 for
each trial prime ell not dividing 2d, so the prime ell itself
cannot be inadvertently removed. The progression product is
computed in a balanced product tree.

## Exact cubic computation, including the jet

Use the relative norm identity of #81. At d=3^j, j>=2 write
R(X)=U(Y)+X V(Y)+X² W(Y) with Y=X³. In the extension of degree
three the norm is

~~~text
N(U,V,W) = U³ + Y V³ + Y² W³ - 3Y U V W.
~~~

Reduce this polynomial modulo Phi_(d/3), and repeat until the
quadratic norm a²-ab+b² at d=3. For the pencil R+T S carry
the value and first coefficient: substitute U+T U_1,
V+T V_1, W+T W_1 in the cubic and discard terms in T².
The resulting first coefficient is

~~~text
3(U² U_1 + Y V² V_1 + Y² W² W_1 -
  Y(U_1 V W + U V_1 W + U V W_1)).
~~~

Norm transitivity makes this exactly the first integer jet, not
a numerical derivative. A separate exact implementation multiplies
the three true conjugates of each pencil at every step and
extracts the powers of X³. It reproduces the entire 41-million-bit
top integer and derivative at n=6561. For q other than 3
the optional general prime-square replay uses binary conjugate
products: N_(2k)=N_k sigma^k(N_k), with the final next factor
added for an odd length, in the ring with T²=0.
Reduction uses X^d=1 and sum_(i=0)^(q-1) X^(i*d/q)=0.
At the base conductor use all q-1 conjugates. This algorithm
has larger intermediate polynomials than the specialized cube.

## Main exact certificate at 6561=3^8

Let W=W_6561, J=J_6561, and D=product of the seven lower W_d.
The exact result is

~~~text
bits(W) = 41352478,  bits(J) = 41343036
gcd(W,J) = 1,  gcd(W,D) = 1
p0 = 45205291,  v_p0(W) = 1,  W = 1 mod 8
~~~

Positive-integer SHA-256 hashes (unsigned big endian):

~~~text
W  e0f31a0de6be68eb46ff227fce1f9a87af7383066ef2d0292921ceccb2445a22
J  0b63d45a07754cbb0f8a02dfc9b735e988c8e00f036158c36c3b92dfca0933d8
D  fb20f38d44700ae40dc8a691be779a398f2befa9a65b79f9dbfeebce96e7b8b6
~~~

These gcds already convert the additional ideal prime of #812
into an odd rational discriminant prime, independently of
any further numerical search. There is also a second proof that
does not rely on the Hilbert word. The split progression
through B=656,100,000,001 contains exactly 5,733,790 primes;
the gcd of W with their full product is exactly p0.
Since p0=3 mod 8, the positive cofactor W/p0 is 3 mod 8 and
coprime to that progression product. It is nonsquare and
hence has an odd-exponent prime above B. All its primes are
fully split and private. Its class 3 mod 8 also forces at least
one above-B odd prime that is a nonresidue for 2 and at least
one above-B odd prime congruent to 3 mod 4, not necessarily
the same prime.

The preceding cutoff improves the 656,100,001 prime cutoff
of #812 by using exact integer norms and one sieve-product gcd,
rather than repeating full mod-p polynomial gcds. It does not
claim knowledge of the larger prime's value.

## Verification and next obligation

~~~sh
python3 Yamamura/Research/check_cubic_two_collision_cuts.py
python3 Yamamura/Research/check_cubic_two_collision_cuts.py --half-stride-bound 50000000 --independent
python3 scripts/verify.py
~~~

The optional extended count uses 50,000,000 half-strides and
may need roughly 1.4 GiB peak when the second exact polynomial
descent is also enabled. The short default verifies the previous
656,100,001 bound. The 48 signed test pencils use both norm
algorithms, ordinary FLINT resultants, and exact Newton forward
interpolation for the jet. Independent exact top conjugate
multiplication, not merely a few mod-p comparisons, matches
the certificate. Python 3.12.16 / FLINT 0.9.0 / SymPy 1.14.0.
Lean checks the cubic linearization, double-contact first-jet
vanishing, and the arithmetic isolated-cofactor odd-prime
criterion. Field-norm transitivity and the large computations
are not claimed as kernel-checked.

What is still missing is a pointwise theorem controlling the
actual same- and cross-packet gcds or producing an isolated
nonsquare cofactor at **every** strict-Q3 odd-square degree.
The finite coprimality of the chosen top packet cannot be
extrapolated; #812 exhibits genuine joint odd cancellations
in other pure-power packets. No final result or main merge.

## Prime-square controls and factor-free angular evaluation

The general conjugate-product implementation is not restricted
to cubic towers. At the actual strict-Q3 prime squares listed
below the top first-jet gcd and the top/lower gcd are both one.
The table is for the top norm after removal of full powers of
every split prime at most one billion. A nonresidue in the last
column proves an odd rational valuation above one billion,
completely split and private, independently of previous
smaller-prime witnesses for these degrees.

| q | split primes tested | removed with depths | nonsquare residue |
|---:|---:|---|---|
| 5 | 2,542,288 | 4,572,551, 19,970,551, 343,274,051, each once | 2 mod 3 |
| 7 | 1,211,179 | none | 8 mod 11 |
| 29 | 62,534 | none | 2 mod 11 |
| 41 | 31,077 | none | 2 mod 3 |
| 59 | 14,867 | none | 7 mod 11 |

The generalized replay is
~~~sh
python3 Yamamura/Research/check_cubic_two_collision_cuts.py --prime-squares 5 7 29 41 59
~~~
The q=59 top norm has 17,119,012 bits. Two concurrent early
implementations were stopped or exceeded memory; the optimized
sparse-reduction replay run in isolation completed successfully
in 143.7 s for its norm and cuts, with both gcds equal to one.
The algorithm does not claim that either gcd is one at an
untested prime square.

There is also a factor-free way to read the angular data on
any isolated support. Let R divide W_d and satisfy gcd(R,d J_d)=1.
Compute a second first jet
K_d=[T]Res(Phi_d,A+T X) and form z=K_d/J_d modulo R.
At p^e exactly dividing R, the unique primitive contact
modulo p lifts to tau with Phi_d(tau)=0 modulo p^e.
The lifted weight at tau vanishes modulo p^e because the
remaining factors of Phi_d contribute units to W_d. In
the two first jets only the term omitting the weight at tau
survives. That term is the same unit in J_d and tau times
that unit in K_d. Thus z is exactly the distinguished contact
modulo every p^e, without knowing any p. In particular
Phi_d(z)=A(z)=0 modulo R. For a coprime exponent a both
1-z and 1-z^a are units, and the Jacobi symbol of
(1-z^a)/(1-z) modulo R is the product of the actual
cyclotomic-unit characters to the rational norm exponents.
Unlike a local residue search it gives a global character
even when the witnessing prime has not been identified.

## All eight packets at 6561 and a prescribed angular bit

The stronger all-level audit finds **both gcds equal to one at
all eight conductors** of 6561. In particular every rational
prime is a contact of at most one primitive root in the entire
stationary algebra. This is much stronger than pairwise
coprimality restricted to primes below a chosen bound.

For each packet the following independent count/product gcd
covers every split prime up to one billion. The removed primes
all have depth one. The cofactor residues are nonresidues, so
there are **at least eight distinct rational odd-valuation
primes above one billion**, one in each packet. The top one
can be chosen above 656,100,000,001 by the stronger cutoff above.

| conductor | split primes tested | removed | cofactor residue |
|---:|---:|---|---|
| 3 | 25,422,713 | none | 2 mod 5 |
| 9 | 8,474,566 | none | 3 mod 5 |
| 27 | 2,824,767 | none | 2 mod 5 |
| 81 | 941,731 | none | 3 mod 5 |
| 243 | 314,003 | 487 | 10 mod 17 |
| 729 | 104,906 | 1,288,873; 14,391,919 | 2 mod 11 |
| 2187 | 34,844 | none | 2 mod 5 |
| 6561 | 11,609 | 45,205,291 | 3 mod 5 |

At the top the exact global root z has SHA-256
04c451784eaf340e2a0c37ed869df8b88cbd14ea29d04a77437d0c6109099523.
Its second-direction jet has 41,343,017 bits and SHA-256
19be3d341498d53d6067a30736366ce94402887bef48136938293e4d61076fb8.
The modular computation checks Phi_6561(z)=0 mod W and
z=25,747,826 mod p0. The Jacobi symbol of 1+z is +1 over W
and **-1 over W/p0**. In particular one additional genuine
rational odd-valuation prime above 656,100,000,001 can be
chosen with 1 plus its unique critical root nonsquare modulo p.
This gives an angular restriction on an unidentified witness:
the observed sign is on exactly the large isolated cofactor,
not solely on its known small-prime part.

~~~sh
python3 Yamamura/Research/check_cubic_two_collision_cuts.py --all-levels
python3 Yamamura/Research/check_cubic_two_collision_cuts.py --angular-root
~~~

Universal pointwise coprimality of the entire stationary
algebra is false: #812 already supplies two actual roots at a
common prime in pure-prime towers. The open question is to
extend an *isolated nonsquare cofactor* test far enough to
cover all prescribed degrees, without assuming that all
contacts always separate as they do at this particular degree.

### Bounded falsification attempt, not a uniform assertion

The two top collision gcds are one for every odd prime q<=59,
including the eleven non-Q3 prime squares in that range. This
was an exact search for a counterexample to top isolation at
prime squares, not a search over individual candidate primes.
It found none in that range. Reproduce the separate check with

~~~sh
python3 Yamamura/Research/check_cubic_two_collision_cuts.py --audit-squares \
  3 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59
~~~

The finite pattern does not establish top isolation uniformly,
and a whole-degree collision-free hypothesis is already false
at n=25 in the lower packet (p=31, as in #805), as well as at
large pure powers in #812. A next structural obligation is to
control only the top split collisions, or only those that can
actually absorb a high odd valuation, rather than assert that
all packets everywhere are disjoint.
