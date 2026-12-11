# Orbit-capacity cuts for the primitive packet at a prime square

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7630690156)),
#626, #644, #650, #660, #661 and #669. Exploration. This is a
support/cancellation result, not an endpoint. The actual finite searches
complement #669's order-q² pairs in much higher q-power degrees: they
do not reinterpret those pairs as primitive at degree q².

## Tame band and spare-degree theorem

Let n>1 be odd, p<n be a prime not dividing n, P=p^a the largest
p-power at most n, b=floor(n/P), and

    H(X) = sum(X^(j−1)/j, j=1..b) over F_p.

The first digit of P F_n(X) is X^P H(X^P). On the nonidentity
n-torsion, the map X↦X^P is Frobenius, so actual singular values
are in exactly the H-zero orbits, up to that permutation. We call
a selected stationary orbit **norm-one** if its root product is one.
In particular this is automatic for nonidentity d-torsion with
gcd(d,p−1)=1, since the product has order dividing d but lies in
F_p. The norm-one fact for nonsplit prime-power torsion was used
in #644; here we apply it to the entire chosen union.

Let a nonempty selection of complete norm-one orbits of odd-order
roots have total degree D. Their product polynomial is separable
and divides H, so D≤b−1. In fact

    D ≤ b−2.

If equality D=b−1 held, the product of all roots of the monic
polynomial bH would be one. It is (−1)^(b−1)b, with 1<b<p.
For odd b this is impossible. For even b it forces b=p−1.
In that case reversing coefficients of H negates H, because
1/(p−j)=−1/j. Thus a selection filling the polynomial must
also be closed under inversion. All selected roots have odd order
and are not 1, so none equals its inverse. Their number is even,
contradicting D=b−1=p−2 odd. This rules out filling the very last
degree slot, even with different conductors or different orbit lengths.
Alternatively, at b=p−1 one has H(1)=0, by pairing j and p−j;
this proves the same spare-degree statement even for selected nonidentity
roots of even order, as long as the selected products are norm-one.

At the first possible boundary b=D+2 the residual monic factor
has degree one. Taking the total root product again shows that its
root is exactly (−1)^(D+1)b. Consequently

    H((−1)^(D+1)b)=0 mod p.

This last condition is a fixed integer numerator test whenever
D is fixed. It does not assert that a boundary prime is sufficient.

## Reciprocal capacity: a factor of two in any nonmaximal band

Put R(X)=X^(b−1)H(1/X) and W(X)=X(H(X)+R(X)). Comparing
coefficients over F_p gives the exact identity

    W'=(b+1)R.

Indeed the coefficient in W at X^j is 1/j+1/(b+1−j).
For b<p−1 the polynomial W has degree b (its leading coefficient
is (b+1)/b), and its zero at 0 is simple. If z is nonzero and
both z,z^(-1) are H-zeros, then W(z)=W'(z)=0. Therefore any
set of D distinct reciprocal stationary roots obeys

    2D+1 ≤ b.

Equivalently gcd(W,W') equals the monic gcd(H,R), and one can
square the **radical** of this gcd and multiply by X to obtain a
divisor of W. Squaring the gcd with multiplicities is not valid
in general. The derivative at an H-zero is immediate from
(XH)'=1+X+…+X^(b−1); at a primitive order-q² root with b<q²
it is nonzero. Thus each reciprocal primitive root costs exactly
two multiplicity slots in W, even though other roots may consume
more. This is independent of the p-adic depths of actual critical
values. It concerns reciprocal pairs only, not unrelated cosets.
The general counting inequality is sharp: the actual n=3^54,
p=11, b=5 control from #644 has two reciprocal cubic roots and
2D+1=5. It is not a prime-square top pair.

## General marked reciprocal bound

For q≡3 mod4, suppose the imaginary quadratic field splits at
p<n, the real mark (q/p)=−1 holds, and two primitive stationary
orbits are inverses. The imaginary splitting and real mark give
p≡3 mod4, and reciprocity makes p a square mod q. The residue
order cannot jump by q since b<q, and cannot be 1 since p<q².
Thus its common odd degree is f≥3. In a nonmaximal band the
reciprocal capacity gives b≥4f+1≥13. In the maximal band the
only eligible p with b<13 are 3,7,11. The first two have
b<2f+2; the last must have f=3, but Phi_3(11)=7·19 is
squarefree. Hence **these below-degree marked reciprocal
pairs require b≥13 and p≤n/13**, with no 2 or 3 mark needed.

## Consequences for simultaneous real, 2, and 3 marks

Let n=q² with q≡23 mod24 prime. Look at a tame p<n carrying
(2/p)=(3/p)=(q/p)=−1 and two distinct primitive order-q² stationary
orbits in opposite quadratic labels. Then p≡19 mod24 and
(−q/p)=1. By reciprocity the latter is (p/q)=1, so the order
of p mod q divides (q−1)/2; it is odd. The lift of this order
mod q² cannot jump by q: then it is at least q, whereas
b²<n since b<p and bP≤n. Thus their common absolute residue
degree f divides (q−1)/2, is odd and not divisible by 3.
It is not 1 as 1<p<q². In particular f≥5.
The two orbit products are one. Therefore D=2f, and b≥2f+2.

Exact evaluation of the boundary numerator of H(−b) gives:

| f | b=2f+2 | Prime divisors of numerator |
|---:|---:|---|
| 3 | 8 | 13, 151, 4091 |
| 5 | 12 | 13, 641, 524490821 |
| 7 | 16 | 17, 421, 12148035741946829 |
| 11 | 24 | 5, 11, 107, 20149, 430343, 29398310846207096903147 |

For f=3 none of p²+p+1 at the three primes admits an odd
prime-square divisor (all three integers are squarefree). Thus
even without a character condition the pair boundary b=8
fails for primitive f=3. At f=5 or 7 the boundary primes
are all 1 mod4, killing the real mark if the imaginary field
splits. None at f=5,7,11 is 19 mod24. The 23-digit prime has a
Pocklington certificate with the single prime divisor 270310241549
of p−1, which exceeds sqrt(p), and base 2. These pin cuts are
exact and do not assume heuristic independence. In particular
any triple-marked opposite pair as above must have b≥13, and if
f≤11 must have b≥2f+3.

If the opposite primitive orbits are inverse to each other,
then in a nonmaximal band the stronger bound gives b≥4f+1≥21.
In the maximal band b=p−1 the only triple-marked prime allowing
b<21 is p=19. The spare-degree bound and f≥5 restrict this
case to f=5 or 7. But both Phi_5(19)=151·911 and
Phi_7(19)=701·70841 are squarefree, so neither contains q².
Thus **all reciprocal triple-marked primitive pairs below
degree require b≥21, hence p≤n/21**. Neither bound says an
orbit must appear at a smaller prime or determines the angular
unit when it does.

## Maximal-band power gaps

The exceptional band b=p−1 itself has a separate uniform cut.
Write n=q² and suppose a primitive order-q² orbit has residue
degree f. Since (p−1)p^a≤n<p^(a+1), a≥2: for a=1 the lower
endpoint exceeds (p−1)² and the upper endpoint is p².
The integer q² divides p^f−1. If f≤a there is not enough
size; if f=a+1 the quotient would be one and n=p^(a+1)−1
would be even. If f=a+2, the interval for n gives

    p < (p^(a+2)−1)/n < p+2,

so the quotient is p+1. For odd f this is impossible modulo
p+1, since p^f−1≡−2. At p≡3 mod4 it is also impossible
regardless of f: reducing (p+1)q²=p^f−1 modulo p would
make −1 a square. Therefore f≥a+3 under either condition.

There is one further cut when f=a+3 is prime and p≥5.
The exact order implies q² divides Phi_f(p)=sum(p^j, j=0..a+2).
The same interval now gives

    p+1 < Phi_f(p)/n < p+3.

For the upper bound, set P=p^a, use
Phi_f(p)=p²P+pP+P+(P−1)/(p−1) and n≥(p−1)P:
the difference (p+3)n−Phi_f(p) is at least
(p−4)P−(P−1)/(p−1)>0. The quotient must be p+2.
Modulo p this forces 2q²≡1, hence (2/p)=1.
So for triple-marked primes and **prime** f the maximal
band requires f≥a+4. In particular f=5 is impossible
there for every p, since a≥2. This power-gap argument is
separate from the bounded Teichmüller scan.

## Exact search and first remaining obligation

The below-degree sweep enumerates quadratic residues mod q and
their unique Teichmüller representatives a^q mod q², tests the
real mark via p≡3 mod4 (the imaginary field is split), and uses
the spare-degree cut before the actual top gcd. That gcd is
computed by a logarithmic geometric sum for Phi_(q²) in the small
quotient by H, without constructing a degree-q² polynomial.
For strict Q3 prime roots q≡3 mod4 up through 25000 it checks
22 eligible marked local primes across 312 roots; no top zero
survives among these **pair-eligible** primes. A separate
maximal-band scan through q≤1000000 checks 1730 eligible marked
primes, before the no-order-jump requirement; none passes that
requirement. These finite statements do not exclude top singletons
in the discarded bands or unmarked/inert support.

Reproduce the exact lower-band and arithmetic checks with:

    python3 Yamamura/Research/check_prime_square_top_below.py --sat 1000000 --below 25000

The independent upper scan uses actual F_n, complete gcd with
1+X+…+X^(n−1), and, for two opposite primitive labels, predicts
nothing from a selected pair alone: it runs both normalized
Teichmüller lifts and the complementary resultant. An independent
chirp fold rechecks the whole local product on positives.
The first completed upper panel used all eligible primes p=kq²+1,
strict Q3 prime roots q≡3 mod4, q≤1800, and marked strides
k ∈ {6,10,18,22,30,34,42,46,54,58,66,70,78,82}.
Of 79 primes (16 triple-marked, including 2 at q≡23 mod24),
the full gcd degrees were 74 zero and 5 one. The adjacent
unmarked-stride panel k ∈ {4,12,16,24,28,36,40,48,52,60,64,72,76,84}
had 80 primes, with 78 zero and 2 one. Neither panel had even
two singular roots, regardless of conductor or labels.
They are bounded negative searches, not an above-degree theorem.

The independent DFT and quotient-resultant controls replay the
known primitive singleton witnesses at q=79 and q=167 from #663,
and the known two-root mixed-square column at n=327²,p=213859
from #467 (full angular residue 174388, nonsquare there).
They validate both one- and two-root paths without counting a
mixed-square or higher-tower witness as a prime-square discovery.

    python3 Yamamura/Research/check_prime_square_top_angular.py --anchors
    python3 Yamamura/Research/check_prime_square_top_angular.py --limit 1800 --workers 3
    python3 Yamamura/Research/check_prime_square_top_angular.py --limit 1800 --workers 3 --strides 4 12 16 24 28 36 40 48 52 60 64 72 76 84

Python 3.12.16 / FLINT 0.9.0 / SymPy 1.14 exact:
6227 reciprocal coefficient and radical checks and 848
maximal-power endpoint checks. The below-degree suite took
8.17 s / 64,164 KiB. The two upper panel elapsed log spans were
515 s and 574 s, overlapping in wall time.

Lean proves the reciprocal double-root capacity including the
disjoint root at zero, and a coefficient weight identity. The
norm-one saturation, band and conductor links and exact boundary
factor checks are written/executable arguments. The all-degree
proof still needs an actual surviving odd valuation or nonsquare
unit for each prescribed n. The specific open problem mentioned
in #669 (an actual marked opposite top pair at a prime square)
is not decided by these exclusion ranges.
