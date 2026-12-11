# Moving witnesses at the two square-root edges

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), #590,
#592, #601, #602. This is not a pointwise selector for all odd squares. It
gives both signs of the actual full normalized unit, with exact asymptotic
counts for a new depth-2m family where the prime grows with the root.
Unlike the fixed offsets in #590/#592, n is a distance roughly 4p^m,
not a fixed distance, from the band boundary. No root-order hypothesis
and no conditional prime-pair conjecture is used.

## Actual normalization

Let p be odd prime, P=p^m (m≥1), n=(2P±1)^2, e=2m,
and b=floor(n/P²). We restrict p to p>5, excluding finitely many specified
bad primes when reducing nonzero constants below. Then b=3 on the
minus edge and b=4 on the plus edge; p∤n. Write
K_b(X)=b sum_{i=1}^b X^{i−1}/i and S_n(X)=(X^n−1)/(X−1).
With F_n(X)=1+sum_{i=1}^n X^i/i, F_n'=S_n and
disc(F_n)=n Res(S_n,F_n) as n≡1 mod8. The p-integral rational
U=p^{e(n−1)}disc(F_n)/n has the same rational square class as the
discriminant. Reduction gives
p^e F_n(X) ≡ X^(p^e) K_b(X^(p^e))/b.
The p^e-power map permutes the n-th roots other than 1, whose
product is 1. Evaluating the resultant at those roots and reversing the
monic factors (n−1 is even) yields
U ≡ b^{1−n} prod_{K_b(α)=0} S_n(α) mod p.
The prefactor b^{1−n} is a nonzero square. A nonzero negative character
of the root product proves rational nonsquareness of disc(F_n),
because a p-integral rational square must reduce to a square.
This certificate is a nonsquare angular unit, not an odd valuation.

Let τ be the p^m-power Frobenius acting on harmonic roots, so that
α^((2P−1)^2) (τα)^4 = (τ²α)^4 α and
α^((2P+1)^2) = (τ²α)^4 (τα)^4 α.
These identities are exact, without orders or approximations.

## Minus edge, Band 3

K_3=X²+3X/2+3, with discriminant square class −39. For τ=id,
each α^n=α and the whole representative is 1. For τ the swap,
αβ=3 and α^n=α^9/81; likewise for β. If T_j=α^j+β^j,
T_0=2, T_1=−3/2 and T_{j+2}=−3T_{j+1}/2−3T_j.
The root product is
(3^9+81²−81 T_9)/(81² K_3(1)) = 61/256.
Exclude primes dividing 2·3·11·13·61. For m odd the exact negative
condition is (−39/p)=(61/p)=−1; for m even no such witness exists.
For odd m the two characters are independent, so the prime density is 1/4.

## Plus edge, Band 4

K_4=X³+4X²/3+2X+4. For irreducibility, the rational-root test on 3X³+4X²+6X+12 excludes
all possible negative fractions −a/b with positive a|12, b|3, while
positive roots are impossible by positivity.
Its discriminant is −8176/27, of square class D=−3·7·73, hence its
splitting field L/Q has group S3 with unique quadratic constituent
Q(sqrt D). Exclude primes dividing 2·3·5·7·73 and primes dividing the
finite number of norms below, so every calculation is on nonzero units.

* τ=id: the representative is C0=Norm_{Q(γ)/Q}(S_9(γ))
  =203832571/6561.
* τ a 3-cycle: the product of the three roots is −4, so
  α^n=(-4)^4/α³=256/α³. The representative is
  C3=Norm(256−γ³)/((-4)^3(-K_4(1)))=1451327/45.
* τ a transposition: let γ be the fixed root, x,y the swapped pair.
  Put U0=x+y=−4/3−γ, V0=xy=−4/γ, k=V0^4.
  Then x^n=kx, y^n=ky, γ^n=γ^9. The representative is
  C_T=S_9(γ)(1−kU0+k²V0)/(1−U0+V0).
  Modulo K_4 this is
  (802624γ²−2804592γ+572396043)/18225.
  Its rational norm is 278775892608825295892209/8968066875.

All three constants are obtained by multiplication on the basis
(1,γ,γ²). The rational classes C0 and C3 have odd valuation at 103
and 5, respectively. The norm of C_T has valuation exactly 1 at 103.
Those primes do not divide 39·61·D. The determinant and parity
calculations are checked in Lean; the Python replay independently uses
rational polynomial resultants.

## Pointwise: almost every prime in both whole bands gives a nonzero unit

This section does not assume either edge shape. Fix **any** large odd
root s, n=s². Take primes in the two whole Band-3/4 intervals
(s/2,s/sqrt(3)] and (s/sqrt(5),s/2), respectively (endpoint rounding is
irrelevant). Then b=floor(s²/p²) is 3 or 4, the leading depth is 2,
and p∤s: a divisor p in these intervals would give the only possible
integer s/p=2, contrary to odd s. Use the same actual normalization
with e=2. Exclude finitely many primes of bad reduction and harmonic
roots at 0 or 1; these cannot occur for sufficiently large s.

For a zero of the complete root product, a harmonic root α must have
order dividing s². If its residue degree is 1 or 2, let d be its order.
Then d|s², p²≡1 mod d, and
p | Res(H_b,X^d−1), for H_3=2K_3 or H_4=3K_4 integral.
If the degree is 3, the whole cubic is irreducible and the norm of α
to F_p is −4. Use instead the multiplicative order d of −4 in F_p:
it also divides s², p≡1 mod d, and p|((-4)^d−1).
This reduces the potentially cubic torsion to a degree-one condition.
In particular if s=q is prime, q>p+1 for every p in both bands.
Neither q|(p−1)(p+1) nor q|p−1 is possible. The case d=1 is excluded
by K_b(1) and −4≠1. Thus for every sufficiently large prime square
there are **no exceptions** throughout both whole bands, rather than
merely a density statement.

For general s, neither K_3 nor K_4 has a characteristic-zero root
of unity: the quadratic roots have absolute value sqrt(3); K_4 is
irreducible with absolute norm 4, impossible for a root of unity.
Consequently all charged resultants are nonzero integers with
log absolute value O(d), from H_b's leading coefficient and the
fixed 2 or 3 complex roots. The norm charge (-4)^d−1 obeys the same
bound. Because p is comparable to s, each small d≤sqrt(s) charges at
most O(sqrt(s)/log s) primes. Each large d>sqrt(s) has at most
2^ω(d) residue classes p²≡1 mod d (d is odd, two roots per odd prime
power), or one class in the cubic case. These give at most
O(2^ω(d)(s/d+1)) candidates. Summing over the divisors of s² bounds
the exceptional primes by O(sqrt(s) τ(s²) 2^ω(s)) =
O_ε(s^(1/2+ε)), uniformly for all odd s. For the last estimate,
τ(s²)=prod(2v_q(s)+1)=s^o(1) by absorbing large primes into q^ε
and absorbing each fixed small prime's polynomial into its exponential;
2^ω(s)≤τ(s²). This is unconditional for all composite shapes as well.
The prime number theorem now gives a pointwise 1−o(1) fraction of
nonzero full units, individually in both bands and in any fixed
relative interior subinterval. This is a substantial simplification
of the zero problem, not a sign theorem. The experimental controls
test both signs among nonzero examples in both bands.

**Fixed-band/depth generalization.** Fix arbitrary b≥2 and e≥1.
With X=(s²/b)^(1/e), the whole interval of primes whose leading depth
is e and band is b has fixed-ratio endpoints comparable to X (for
large s). O(log s) primes dividing s can be discarded. For a zero
from any residue factor degree f≤b−1, use d=ord(α)|s²,
p^f≡1 mod d, and p|Res(H_b,X₀^d−1), where X₀ is the polynomial
variable and H_b is the ordinary integral clearing of K_b.
All these integer resultants are nonzero. To see this for arbitrary b
without a root-location theorem, multiply
G_b(z)=sum_{j=0}^{b−1} z^j/(j+1) by 1−z:
the result is 1 minus a positive weighted sum of z,z²,…,z^b,
with weights summing to 1. For |z|<1 this cannot vanish; on |z|=1
equality forces all these powers equal to 1, hence z=1, but G_b(1)>0.
A root at 1 on reduction contributes S_n(1)=n≠0 and is not counted.
For each odd prime power dividing d, at most f units satisfy u^f=1
because its unit group is cyclic. Thus there are at most f^ω(d)
classes modulo d, regardless of whether f is coprime to d.
The same small/large split at sqrt(X) gives
O_{b,e}(sqrt(X) τ(s²)(b−1)^ω(s) + log s) = O_{b,e,ε}(s^(1/e+ε))
exceptions. For f≤2 this recovers the elementary bit of the previous
argument; the cubic norm is stronger specifically for the
zero-exception-free prime-square result at depth 2. The general
argument applies to fixed bands, not to a band growing near s.

For the sign problem with a prescribed s one can equivalently evaluate
the two quadratic characters of the **fixed-for-that-s** rationals
C_b(s)=Res(K_b,S_{s²}) at primes in their respective bands. These
rationals have no reduction zeros at almost every such prime by the
argument above. Independence of the *edge* constants as p varies
does not control these two moving large-height rationals in prime
intervals of size comparable with s. It would be incorrect to use
Chebotarev for fixed extensions to infer that pointwise assertion.

## Exact prime distributions and block counts

Fix m. In each rational Frobenius class of L/Q for which the power
τ is identity or a 3-cycle, the applicable rational class C0 or C3
is independent of D. Indeed it has an odd valuation at 103 or 5.
The quadratic compositum with L therefore halves that class by sign,
by [Chebotarev over number fields](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-s.pdf).
A transposition τ occurs only when p is a transposition prime and m
is odd. In M=Q(γ) a transposition prime has exactly one degree-one
prime, and it is inert in L/M=M(sqrt D)/M. The odd 103-valuation
of Norm(C_T) excludes both C_T and D C_T being squares in M.
Thus adjoining sqrt C_T to L gives a biquadratic extension over M:
among degree-one primes inert in L/M, half have negative C_T by
Chebotarev over M. Prime ideals of larger degree have norm ≤X only
above rational primes ≤sqrt X, so discarding them changes no natural
prime density. This proves exact 1/2 plus-edge negative density for
every m, accounting for m parity and m mod3 before choosing the class.

For odd m, the lower and upper negative events are independent,
including after fixing the rational Frobenius class of K_4.
The quadratic coordinates −39, 61 and D are independent (use 13, 61,
7); adjoining their square roots to L has relative rank two.
In the rational C0/C3 cases their further independence follows by
103 or 5. In the transposition case work over M: the three rational
quadratic coordinates remain independent (take norms, [M:Q]=3),
and C_T is independent from their span by the 103-valuation of its
norm. Chebotarev over M and the same unique degree-one argument
give joint density 1/8. No independence of primes at different degrees
is needed or asserted.

For a strict-Q3 block N=2^K, let
a_m=(sqrt(3N/2)/2)^(1/m) and b_m=(sqrt(7N/4)/2)^(1/m).
The two p-intervals from 3N/2 ≤ (2p^m±1)^2 < 7N/4 differ from
[a_m,b_m) by bounded endpoint errors in p. These are fixed-ratio
intervals for fixed m. If L_m=Li(b_m)−Li(a_m), the number of distinct
certified degrees from these probes is asymptotic to 3L_m/4 for odd m
and L_m/2 for even m. The signs correspond to different roots mod4,
so even paired p contributes two different degrees. When m is odd,
the number of primes certifying both neighboring roots in the same
block is asymptotic to L_m/8. In particular at depth 2 this gives
order sqrt(N)/log N degrees in **every** sufficiently large Q3 block
using probes p near half the square root. This does not imply that
the roots themselves are prime. It does not certify an arbitrary
given root, or compete with wider non-edge families on density alone.

Verification boundaries: Lean checks the edge bands/exponents,
the trace identity, the cyclic and swapped products, rational
determinants and the valuation coordinates. The resultant connection,
number-field interpretation and asymptotics are written mathematics.
Replay the independent finite-field controls and dense original
polynomial comparisons with:
    python3 Yamamura/Research/check_square_root_edge.py
    python3 scripts/verify.py
See the companion failure note for a pointwise obstruction.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.SquareRootEdge` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,202 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.SquareRootEdge` compiles under Lean 4.36 and is kernel-checked: the square-root edge band and exponent arithmetic, lower/upper Frobenius power identities, trace and cubic determinants, and order-independence controls behind the pointwise fixed-band torsion exclusion. Registered as graph node `square-root-edge-input`. The analytic pointwise bounds, discriminant linkage, and Chebotarev densities remain unformalized.
