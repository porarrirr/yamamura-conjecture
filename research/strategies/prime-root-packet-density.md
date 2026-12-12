# Density one for prime roots in every sufficiently large strict Q3 block

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#584](https://github.com/porarrirr/yamamura-conjecture/pull/584),
[#604](https://github.com/porarrirr/yamamura-conjecture/pull/604),
[#606](https://github.com/porarrirr/yamamura-conjecture/pull/606).
The delta over #606 is every-block density **one**, not one half or a
statement along a bounded-gap subsequence of blocks. The delta over
#584 is a relative density theorem **on prime roots, even in pointwise
short prime intervals**; a density theorem on all integer roots does
not imply this. We use #584's disjoint adaptive Gaussian-prime lemma
as written mathematics, not a claimed Lean proof of its analytic input.

## The pointwise-window theorem

Fix an odd a≥1, a *reduced* root progression q≡u mod Q, a finite set
of primes S, and ε>0. Here q is a prime root parameter and s=aq.
Let N=2^K. Consider any interval (T,T+H] of q's in the root range
whose s² lies in [3N/2,7N/4), with H≥T^(7/12+ε).
For every fixed r≥1, for all sufficiently large K there are r adaptive
probe primes p_i in a single Band-2 interval valid for the whole Q3
block, independent of the choice of (T,H). The primes distinguish
1−2^(−r)+o(1) of the prime roots in the progression by a negative
full discriminant unit. Each of the certified discriminants has at
least one genuinely odd rational valuation at a prime outside S.
Among these prime roots the fraction at which the observed two-packet
rows have rank two is
\[
  1-3\cdot2^{-r}+2\cdot4^{-r}+o(1).
\]
At such roots, the two actual cyclotomic packets have independent
valuation-parity columns outside S; in particular they involve two
distinct primes outside S in the rank-two assertion. We do not say
that both those primes are odd in the *full product*.
For either lower bound, taking r arbitrarily large after fixing a
desired accuracy yields a relative density-one result. All errors
here are uniform in the allowed root windows, but no rate uniform
in r is asserted. Taking a=1 yields prime-square degrees themselves.
The window length is measured in **root** coordinates, not degree.
The growing-panel argument below additionally gives a rate:
for some c>0 the exceptional proportions in both assertions are
O((log log T)^(-c)), uniformly in those windows. It uses a uniformly
rough Gaussian detector pool and an upper sieve for the exceptional
prime roots, rather than treating the panel modulus as fixed.'

## A common whole-block Gaussian detector interval

Let W=(log N/log log N)^11 and
e=floor(log N/log W), P=N^(1/e). Then P=W(1+o(1)): before
exponentiating, the discrepancy in log is
O((log W)^2/log N)=o(1). The admissible interval
\[
 x=(3N/5)^{1/e}\ \le p\le\ (7N/10)^{1/e}
\]
lies strictly inside the common Band-2 region. Indeed 2p^e≤7N/5<3N/2
and 3p^e≥9N/5>7N/4, so e is the leading depth for these primes
and all the degrees in the block. The ratio of the interval length to
x^(10/11) tends to
\[
  \lim P^{1/11}\frac{\log(7/6)}{e}
     =11\log(7/6)>1.
\]
This follows from exp(t)−1~t and e~log N/log W; the strict inequality
also follows from log(7/6)≥1/7. Thus the interval contains
(x,x+x^(10/11)] at its *critical* scale W, without an extra power
of log N.

Use the fixed-progression and disjoint-period lemma of [#584,
Sections 1–3](https://github.com/porarrirr/yamamura-conjecture/blob/f94dd93dc5c165713827ccfe81af397aa5012a70/research/strategies/disjoint-short-detectors.md)
on this probe interval. Its analytic input is [Matomäki's short
shifted-Gaussian prime sieve](https://www.impan.pl/shop/en/publication/transaction/download/product/82095),
Theorem 1 and Eq. (2), with the fixed-congruence modification and
conflict estimate proved there. For clarity the invocation is:
for a fixed odd squarefree K0, fixed r, and all sufficiently large
x, in (x,x+x^(10/11)] one may select r distinct primes p≡3 mod 8,
p≡−1 mod K0, for which all prime factors of (p−1)/2 are 1 mod 4,
and the shifted halves are pairwise coprime. One does not infer a
simultaneous prime result from the existence theorem alone:
#584 first bans a fixed set of small factors with a common
positive half-sieve margin, then bounds conflicting pairs
sharing a larger factor and uses a union bound. Its fixed input
K0 and r are the same fixed parameters used here.

Take K0 to contain every odd prime factor of aQ and the odd
primes in S. Put d_i=ord_(p_i)(−2)>1. These odd periods divide the
shifted halves (−2 is a square at the chosen p_i), are pairwise
coprime, and are coprime to aQ. All their primes are 1 mod 4.
Their product D is at most O_r(W^r) = (log T)^(11r+o(1))
up to constant factors. No period or probe here is a fixed
finite bank reused for all K.

## The exact prime-residue sign law

Let n=s², L=lcm(1,...,n), S_j=(X^j−1)/(X−1), and
\[
 A_s=\operatorname{Res}(S_s,L F_n),\qquad
 J_s=\operatorname{Res}(S_n,L F_n),\qquad B_s=J_s/A_s.
\]
These are positive nonzero integers (nontrivial roots of unity are
in conjugate pairs, S_s divides S_n, and F_n and F_n' have no common
root), and J_s differs from the discriminant by a positive rational
square. For each m=s or m=n the local leading scaling
p^e F_n≡(X+X²/2)^(p^e) gives
\[
 \operatorname{Res}(S_m,p^eF_n) \equiv
       2^{1-m} S_m(-2) \pmod p.
\]
To see the factor and exponent, reverse the resultant for
X(X+2)/2 against S_m: the sign is +, S_m(0)=1, and
reduction Frobenius to the p^e power acts trivially on the
resultant in the base field. Since m is odd, 2^(1−m) is square.
Changing the normalization from p^e to L scales the resultant
by a unit to the even power m−1. Hence the two sign bits of
(A_s,J_s) are exactly the bits of (S_s(−2),S_(s²)(−2)).
The second bit is that of the **whole** discriminant, not a
partial-packet witness. The change of basis from (A,J) to (A,B)
is invertible over F_2.

For q in a selected reduced class, s=aq is a unit modulo d_i;
in actual windows this holds automatically, since q exceeds all p_i
and d_i, and a is coprime to d_i. As d_i>1, neither component has
a zero. Fix i and choose c_i²≡−1 mod d_i. On units the four elements
s, −s, c_i s, −c_i s are distinct. Writing x=−2 mod p_i,
for any nonzero packet we have
\[
 S_{-m}(x)=-x^{-m}S_m(x),
 \qquad S_m(x)= (x^m-1)/(x-1)
\]
with the latter formula extended to integer m. The factor −x^(−m)
is a nonsquare, since x is square and p_i≡3 mod4. Negation of s
flips the first bit and preserves the second. Multiplication of s by
c_i flips the second bit since its squared exponent is negated
mod d_i. Thus every four-element orbit has **all four bit pairs
exactly once**, on units, not merely on average over all integers.
The same is true in the q coordinate because multiplication by a
is a permutation of units modulo d_i.

CRT on **unit groups**, with gcd(D,Q)=1, now gives exactly
φ(D)/4^r reduced combined residue classes for each prescribed
matrix of r two-bit rows, after imposing the fixed class modulo Q.
Local square at all selected primes is exactly the 2^(−r) fraction
of these classes with no negative J bit: each residue represents an
even valuation with nonzero unit. The all-zero *two-packet* row
matrix has fraction 4^(−r). Among the 4^r equally likely matrices,
rank two is equivalent to choosing a nonzero first column and a
second column neither zero nor equal to the first. Its count is
(2^r−1)(2^r−2); the first column has exactly 2^r−1 possibilities
and each excludes two of the possible second columns.

## Passing from reduced classes to prime roots

Use [Baier–Zhao, On Primes in Quadratic Progressions, Lemma 6](https://arxiv.org/pdf/math/0701577):
for H≥T^(7/12+ε), H≤T, reduced residue classes, and a modulus
bounded by a fixed power of log T, the Λ-weighted prime theorem
in the interval has main term H/φ(the modulus) and error
O(H/log^C T) for any fixed C. It applies to QD above. Take C
larger than the fixed modulus exponent and several more units:
the error is uniform and is o(H/φ(QD)) **per class** before summing
the relevant classes. Prime powers contribute O(sqrt(T) log² T)
in total even for such windows, which is negligible compared
with H/φ(QD). Dividing the prime weights log q by log T gives
1+o(1) uniformly since q≍T. The size of the denominator prime
population is asymptotic to H/(φ(Q) log T). This proves the stated
row distribution and relative densities. Using a long-interval
Siegel–Walfisz error with numerator T in place of H would *not*
give the power-short windows.

## From probes to actual odd valuations outside S

For any odd ell in S, (ell/p_i)=+1: p_i≡−1 mod ell and
p_i≡3 mod4 give the two cancelling reciprocity signs. Also A_s
and J_s are odd. Indeed at 2 the reduction of 2^E F_n for
E=floor(log_2 n) is the monomial X^(2^E), and its resultant
evaluated on any odd-order nontrivial root is a unit. Replacing
2^E with L does not change this. Thus in the sign characters of
A_s and J_s, 2 and the forbidden primes never contribute.
For any observed nonzero J bit, J_s has an odd-valuation prime
outside S. More generally each row is the sum over allowed primes
ell of their **actual** parity row
(v_ell(A_s),v_ell(J_s)) mod 2, weighted by the bit for (ell/p_i).
Consequently observed rank two forces actual rank at least two
outside S. Switching to (A,B) does not change that rank. This
proves two distinct actual primes carrying independent parity
rows, without needing to factor these huge integers. It does
not force both valuations of J_s to be odd.

There is a remaining pointwise obstruction to using **just the
selected r probes**: with exactly the same asymptotic and the same
short intervals, a positive fraction 2^(−r) of prime roots is
locally square at all those probes. This is not a square
discriminant claim. The companion note gives a concrete example
with a different probe certifying the same degree.

## Growing-panel rate, without a large-modulus prime asymptotic

This gives a quantitative strengthening of the preceding fixed-r
result. At the detector scale x put y=x^(10/11),
B0=floor(log log x), and let U be the product of the primes
ell≤B0, ell≡1 mod4, not dividing the fixed K0. The elementary
prime Chebyshev bound gives U≤exp(O(B0))=(log x)^O(1).
We claim the Gaussian pool may additionally require
gcd((p−1)/2,U)=1, with the uniform bound
\[
 |\mathcal P| \gg_{K_0} \delta_U\,y/(\log x)^{3/2},
 \qquad \delta_U=\prod_{\ell|U}(\ell-2)/(\ell-1).
	ag{1}
\]
Here is the uniformity check for extending #584 from fixed U.
No uniformity in the fixed input K0 is needed.

* In each allowed class of (p−1)/2 modulo R=K0 U, the lower
  and upper sieves use the moduli 8Rd and 4Rd, respectively.
  Restrict their level by R, or by a larger fixed log power.
  Since R=(log x)^O(1), this changes the limiting sieve
  parameters by o(1). The constants in the dimension estimates
  are uniform: omitting sieve primes only decreases the ratio
  of local products appearing in the dimension bound.
  Matomäki's Lemma 3 already sums over the enlarged moduli
  and maximizes over their reduced classes. The map d→4Rd
  (or 8Rd) is injective, and the new coprimality condition on
  the l sum has a bounded indicator. Per-class remainder terms
  O(y/log^A x) can be summed over R choices because A can be
  taken arbitrarily large. The polynomially smaller |L|x^θ₀ term
  of Proposition 7 remains negligible even multiplied by R.
* The lower product is multiplied by f(K0,3)/φ(R), where
  f(K0,3)=prod_(ell|K0, ell≡3 mod4)(1−1/(ell−1))^(-1).
  The upper product is multiplied by f(R)/φ(R); its n₀ sum
  must omit the 1-mod-4 primes of R, multiplying its main term
  by the inverse of their f factors. This is the same
  cancellation as #584, but the omission in the n₀ sum now
  needs a uniform estimate, given next.
* Write a(n)=u(n)f(n) as in Matomäki Lemma 4, and
  a_R(n)=a(n)1_(gcd(n,R)=1). To delete the Euler factors of
  ell≡1 mod4 dividing R, convolve a with the coefficients
  h_R of the inverse factors
  (1−z)/(1+(f(ell)−1)z), z=ell^(−w).
  On each prime power ell^j, j≥1, their absolute values
  are f(ell)(f(ell)−1)^(j−1).
  Since all varying ell≤B0,
  \[
    \sum_m |h_R(m)|m^{-3/4}
     \le \exp(O_{K_0}(1+B_0^{1/4}))=(\log x)^{o(1)}.
  \]
  The signed sum at w=1 is
  P_R=prod_(ell|R,ell≡1 mod4) f(ell)^(-1)
  =(\log x)^{-o(1)}, since even summing reciprocals over all
  integers up to B0 bounds its negative log by O(log B0).
  For t≥t₀=exp(sqrt(log x)), split the convolution at
  m=sqrt(t). The upper part contributes
  O(t^(7/8)(log x)^o(1)) using the O(v) bound for the original
  summatory function and the displayed moment estimate.
  For the lower part, Matomäki Lemma 4 and Taylor expansion
  of (log(t/m))^(-1/2) give the main term
  C P_R t/sqrt(log t); their combined error is
  O(t (log t)^(-3/2) (log x)^o(1)).
  Indeed the absolute sum with extra log m at w=1 is bounded
  by the moment estimate at 3/4. Both errors are o of the
  main term, uniformly for the indicated t. In Lemma 5's
  partial summation, t<t₀ contributes at most
  O((log x)^(1/4)) to its kernel integral before division by
  the common log factor, by the unrestricted Lemma 4.
  The main integral is of order P_R sqrt(log x); that initial
  contribution is still negligible. The prime p₂ in Lemma 5
  is ≥x^(1/α), so it is not among the primes being omitted.
  This checks the required uniform cancellation.
* Thus both constants retain the same relative factor
  f(K0,3)/φ(R); their original strict positive margin is
  uniform. For each ell|U there are ell−2 allowable classes
  (excluding 0 and −1/2). Summing the lower bound over them
  gives (1).

To obtain disjoint periods in this rough pool, uniformly for
B0<ell≤(log x)^6 the Selberg upper bound of #584, Section 2,
gives
\[
  |\{p\in\mathcal P:p\equiv1\bmod\ell\}|
       \ll_{K_0}\frac{\delta_U y}{(\ell-1)(\log x)^{3/2}}
\]
for ell≡1 mod4. The proof remains uniform since it uses at
most R progressions, and its O(x^(6/100)) per-progression
error is negligible even after this polylogarithmic multiplier.
Its Mertens product factors for omissions are already written
as the explicit factors of U and ell in #584. The fraction of
conflicting unordered pairs is O(1/B0) after summing the squared
upper bounds via (1). For ell>(log x)^6, two distinct probes
sharing ell must have ell≤y, and all such pairs total
O(y²/(log x)^6), by plain lattice counting. This is
o(|P|²/B0), since δ_U=(log x)^(-o(1)).

For the resulting graph on the probes, with M vertices and E
edges, take a random ordering and retain each vertex that is first
among itself and its neighbors. The retained vertices form an
independent set, and their expected count is
sum_v 1/(1+degree(v)) ≥ M²/(M+2E). Thus at least c₀ B0
pairwise disjoint shifted halves exist, for a constant
c₀=c₀(K0)>0. Select r=floor(c₁ log log x) of them with
0<c₁≤c₀/2 fixed and, if necessary, decreased. Then
D≤(2x)^r has log D=O(log x log log x), whereas
2^(−r)≪(log x)^(−c)≍(log log T)^(−c) for some c>0.

Crucially, we do **not** apply the short Siegel–Walfisz theorem
modulo this growing QD. For any H≥T^η with fixed η>0,
the [Montgomery–Vaughan interval Brun–Titchmarsh bound](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf),
Theorem 2, bounds the prime count in every reduced class
modulo QD by 2H/(φ(QD)log(H/(QD))). Its denominator is
≫_η φ(QD)log T since QD=T^o(1).
There are exactly a fraction 2^(−r) of combined classes with
no negative J sign, and at most 3·2^(−r) with rank below two.
Summing the upper bound gives O_{a,Q,S,η}(2^(−r) H/log T)
exceptions even for these shorter intervals, as an **absolute**
count, not a relative prime asymptotic. When H≥T^(7/12+ε),
only the fixed modulus Q is needed for the denominator
asymptotic from Baier–Zhao. This gives both relative rate claims.

For ordinary odd root parameters in a fixed compatible
progression (even when not prime), each detector has at most
1/√d_i proportion singular, with d_i≫log x from
p_i|((-2)^d_i−1). Away from that set the same four-cycle is
free even on nonunits: c_i−1, c_i+1, and 2 are units.
Discard p_i|s separately, at cost O(r/x+r/H). With
c₁ log 2<1/4, the union of the singular fractions
is O(r/sqrt(log x))=o(2^(−r)). The rest is counted by
complete CRT cycles and one residual tail O(D/H),
so the same rate holds, including for composite parameters,
if H≥exp(C log log T log log log T) for sufficiently
large fixed C. The composite denominator differs negligibly
from the lattice denominator by Brun–Titchmarsh.
All thresholds here are asymptotic; no explicit effective
starting block is claimed.

## Verification boundaries

Lean checks finite opposite-fiber transfer, CRT on unit groups,
the column count and rank implication, and explicit arithmetic
anchors. The shifted Gaussian sieve, short-prime theorem,
local resultant connection and asymptotic assembly are prose.
The exact Python replay also checks full reduced-class CRT
histograms (including a composite period), independent dense
packet resultants assembled from the original scaled coefficients,
five distinct finite Q3 panels and the concrete pointwise miss.

    python3 Yamamura/Research/check_prime_root_packet_density.py
    python3 scripts/verify.py


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PrimeRootPacketDensity` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,202 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.PrimeRootPacketDensity` compiles under Lean 4.36 and is kernel-checked: unit-group CRT fiber transport, four-phase opposite counting, the exact rank-two count `1−3·2^(−r)+2·4^(−r)`, independence of two observations, and anchor arithmetic behind the every-block density-one theorem on prime roots. Registered as graph node `prime-root-packet-density-input`. The analytic uniform sieve and discriminant linkage remain unformalized.
