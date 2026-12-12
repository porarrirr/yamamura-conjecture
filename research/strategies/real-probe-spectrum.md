# A common real probe constrains one-site cancellation at 953²

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7647111699).
Mathematical exploration on node target. Related to #689, #720, #724, #725 and
[#730](https://github.com/porarrirr/yamamura-conjecture/pull/730). No changes to Target, Result, status, route, verification or toolchain.

## Statement

For the actual harmonic polynomial at n=953² there is a prime p>n
fully split at conductor 953 at which the **lower** norm has an odd
real branch depth. This separate selector uses a circular unit rather
than the angular part of the upper harmonic norm. It detects every
primitive degree-119 frequency, with its full length-four binary
filtration in the real field.

More precisely, call a rational prime *jointly visible* if the
filtered word from pairing either of the two real layers with all
translates of the same unit is nonzero. If p is the **only** jointly
visible prime other than the actual anchor 1907, then:

* The lower valuation word and the common unit angular word at p are
  invertible in the primitive spectral quotient.
* The upper parity word is zero or is a sum of proper-period words.
  If it is nonzero, it has at least seven odd valuations in distinct
  real branches. At equality the seven branches form a full order-seven
  coset in the real Galois group (not seven arbitrary points).
* Thus if this one companion is shared odd, its upper norm must have
  at least seven odd real branches, and p splits already at 953².
  A shared-odd companion with one, three or five odd real branches
  cannot by itself satisfy these two independent probe equations.
* Under full rational squareness, if the upper total at this companion
  is even, its lower odd real branches number at least two.

The last two bullets are conditional; they neither show that the sole
companion is shared odd, nor that there is only one. They narrow the
remaining square-compatible mechanism rather than proving the
discriminant nonsquare. The augmentation-two quotient in #724 and
the mixed word in #725 need not select these same primes.

## The common-probe argument

Write q=953, A=L F_(q²), K=Q(zeta_q), K0=K^+,
and let c be inversion. In K put

    alpha = A(zeta_q)
    beta  = Norm_{Q(zeta_(q²))/K}(A(zeta_(q²))).

The real values a=alpha*c(alpha) and b=beta*c(beta) are totally
positive. Their rational norms multiply to the cleared discriminant
resultant. Set

    e = zeta_q^(-(q+1)/2) (1+zeta_q).

This is fixed by c and is a unit, because Phi_q(-1)=1 and a root
of unity is a unit. Write sigma for the generator induced by exponent
3 on K0, M=476 for its order. At a rational prime p take the two
length-M words of Hilbert bits, summing over the places above p:

    w^a_p(k) = sum_v (a,sigma^k(e))_v
    w^b_p(k) = sum_v (b,sigma^k(e))_v.

The bit convention is 1 for symbol -1. Both words have global sum zero
by quadratic Hilbert reciprocity.

* The real places contribute zero by total positivity of a and b.
* At 2, for unramified dyadic unit pairs write each input as a
  Teichmüller unit times 1+2u. The quadratic Hilbert pairing is the
  trace of the product of those jets over F2 (see #689). The lower
  jet is inversion-invariant, by the three surviving exponents
  M2/2, M2, 3 M2/2, where M2 is the largest power of two below n.
  Norming by inversion kills the jet. The upper jet is rational
  scalar already in K: the nonconstant jet sums to zero along the
  q-fold relative lift fibre as in #725. Inversion kills this jet
  too. Roots of unity of odd order are squares and do not affect
  the pairing. Equivalently one may check the jets after passing to
  K, because the unramified dyadic residue inclusions are injective.
* At q both harmonic values are units (only the last term of A
  survives modulo q); e is a unit.
* For odd p different from q, if the order of p modulo q is even
  it contains c. The relative unramified residue degree of K/K0
  is then 2, and both real norm valuations are even at every place.
  Pairing with a unit makes their words zero before filtering.
  If the order is odd and >1, it has an order-seven or order-seventeen
  subgroup in the real group. The tame formula is invariant under
  that subgroup, so the words have period 68 or 28 respectively.

Hence, after applying D=(1+T^136)(1+T^56), both global equations
have only p=1 mod q terms. Unlike the fold to length 119, this
projection does not kill the length-four binary filtration. Put
R=F2[T]/(T^476-1), and S=F2[T]/(Phi_119(T)^4).
In characteristic two, T^476-1=(T^119-1)^4, and
D is a unit in S and kills the other primary factors in R.
Consequently a filtered word is zero if and only if its class in S
is zero.

At a split prime index the real places by sigma. Let V and W be the
two integer valuation parity words and U the unit angular word.
The unfiltered pair of words is (V(T^-1) U(T), W(T^-1) U(T))
in R, by the tame formula (one input is a unit). All words have
consistent orientation because the same unit is used in both rows.
At the anchor the upper term is zero whereas the lower term after
filtering is a unit in S. Therefore the sum of the other lower
terms in S is a unit (in particular nonzero). If there is only one
jointly visible prime, that prime has a unit lower product and zero
upper product. In a commutative ring a unit product makes both
factors units, so W(T^-1)=0 in S. Inversion preserves this quotient,
giving the same conclusion for W.

## Why a silent upper parity word costs at least seven branches

The kernel of R -> S has dimension 476-384=92 over F2. It contains
the periods 68 and 28, whose dimensions are 68 and 28; their
intersection is period 4, of dimension 4. Thus the kernel is exactly
their sum. On each of the four residues modulo four, the Chinese
remainder coordinates (i mod 7,j mod 17) express the word as
r(i)+s(j). A nonzero such word must meet every row or every column:
if a row and a column are both zero, the rectangle identity forces
every entry to vanish. Hence the nonzero weight is at least seven.
For weight seven, exactly one of the four blocks is nonzero and the
only pattern is one 17-coordinate repeated at all seven 7-coordinates.
Indeed if the two small words have weights r and s, the block has
weight r(17-s)+(7-r)s, equal to 7 just for (r,s)=(0,1),(7,16).
This is a coset of the subgroup of order seven, even after reversing
the orientation of the indices.

The logic also gives a general support bound: on a block for a
cyclic real Galois group, with zero class in the full primary quotient at all primitive odd
frequencies, a nonempty parity word needs at least the smallest
odd prime dividing the group order. The product of the differences
over its prime-order directions annihilates such a word. If the
support is smaller than every axis size, take a supported point
and along each direction take a coordinate absent from the support
in its prime-subgroup block. The corresponding product of
translations isolates that supported point, a contradiction.
For a power-of-two order there is no odd direction and the
projected kernel is zero. This bound uses the whole filtration,
not just the parity sum at the trivial character.

At q² a split-at-q odd prime p>n that does not split at q² has no
upper contact: the q−1 rows r=1,...,q−1 of the binomial remainder
X^q-y would all have to vanish, but the rational function
sum_(0<=j<q) y^j/(r+qj) has nonzero numerator of degree <=q−2
for primitive y (clear denominators and evaluate numerator at 0).
See #725. In particular any positive upper demand is in the full
split-lift sector.


## Independent payoff of the all-prime singleton at 113²

The same proof applies for q=113, with M=56, the single odd-direction
difference D=1+T^8, and the primitive quotient modulo Phi_7^8.
Use the two known lower-only primes 227 and 8878411 from #730.
Their lower filtered masks are 0xddc87b6b74d0a1 and
0x174dfaf308712a; their upper words are zero. Crucially their
**sum** 0xca8581987ca18b is a unit in the primitive quotient,
although the second mask alone is not. Therefore there is an
additional jointly visible split prime with odd lower depth. At
113² any such new lower prime is >10^9 by the exact #730 lower
sieve, and has a unique lower root at every prime by its
all-prime adjugate certificate. We use those as pinned external
claims from #730; our standalone replay rechecks the two displayed
anchors, depth parities and sum, not the full sieve or the
all-prime singleton calculation.

If there is only one further jointly visible prime then it is
this prime with odd *rational* lower depth. Either the full
discriminant is odd there, or the upper norm has odd rational
depth and its parity word has period 8. At least seven odd upper
real branches are then required, precisely an order-seven coset
when the count is seven. Indeed the kernel consists exactly of
period-8 words (dimension 56-48=8). This turns the abstract
constraint into a direct odd-valuation alternative for a
previously unidentified lower prime. It does **not** re-prove
the already known 113² nonsquare, and it does not rule out
multiple jointly visible primes or the heavy upper alternative.

The number-field argument for the real unit is the same with 113:
both harmonic inputs normed by inversion have zero dyadic jet,
the order-even places give even valuation, and any odd nonsplit
residue order contains the subgroup of order seven.

## Exact anchor and limits

The 39 short gcd checks at all eligible p<=n split at q leave only
1907. Its roots 1461,1094 have nonzero divided digits 551 and 404,
so the two lower odd labels in K are 0,805, or 0,329 in K0.
There is no upper contact (the relative degree q exceeds the
degree of the short leading polynomial). Evaluate e in all 476
real places at 1907. The filtered lower word has weight 244
and gcd 1 with Phi_119^4 in F2[T]; the upper word is zero. One uses
the same e in both global equations. The possible even-residue
contributions and all odd nonsplit ones have been removed, not
assumed absent. The numerical test is entirely below the degree;
the consequence for the unknown companion is uniform in p.

This does not rule out multiple jointly visible primes with
mutually cancelling upper words. It also does not rule out a
square-compatible lower-only companion, or a heavy upper pattern
with seven or more odd real branches. Next: use the actual harmonic
roots to bound or exclude these silent upper cosets, beginning
with the single seven-point orbit at equality; alternatively,
find a second unit or switched probe whose joint constraints
exclude the many-prime compensation. The two original Hasse
products and full local squareness remain unexcluded in general.

Lean checks the common-multiplier and rectangle lemmas, not the
number-field pairing or the actual computation. Replay:

    PYTHONPATH=/path/to/python-flint python3 Yamamura/Research/check_real_probe_spectrum.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
