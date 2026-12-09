# Fourteen simultaneous third-band witnesses by the negative exponent

Refs #1 (target, exploration), #151/#174/#202 (normalized band
and third-band norms), #179 (mixed symmetry), #177/#189/#204
(second-band primitive constructions).
Primary role: mathematical research. Target/graph/route unchanged.

## Statement

There is an explicit set of 14 primes such that, for every fixed
a>=3, a positive lower logarithmic proportion of roots in an
explicit arithmetic progression yields odd square degrees n=s²
with v_2(n−1)=a in the hard dyadic quarter, and **every one of the
14 primes** witnesses nonsquareness of the discriminant in the
third band, with its own exponent. This is not a claim about all
odd squares, an ordinary natural density, or a growing prime set.

## Exact negative-exponent criterion

For p>13, let alpha,beta be the roots of 2X²+3X+6; these
are distinct, nonzero and not 1. Their product is 3. Write L=lcm(ord(alpha),ord(beta))
in the splitting field over F_p. Assume p∤n, n=s² with s odd,
3p^e<=n<4p^e, and n=-1 mod L. With G_n=(X^n−1)/(X−1),
G_n(alpha)=−alpha^(-1) and similarly for beta; their product is
1/3. In the normalized resultant the remaining scalar from
H_3=X(X−alpha)(X−beta)/3 is 3^(-(n−1)), a square. The mod-p
reduction of p^e F_n is H_3^(p^e); its extra Frobenius power
does not change the square class. The scaled discriminant is
therefore a unit of square class 3 since n is a unit square
and n=1 mod4.

Here is exactly when this negative-exponent approach can use the
character (3/p)=-1 for a square n:
* If the quadratic is irreducible over F_p, Norm(alpha)=3.
  A nonsquare norm implies alpha is nonsquare in the cyclic
  group F_(p²)^*, so its order contains the full 2-part of p²−1.
  This is incompatible with L|s²+1, since v_2(s²+1)=1.
* If split and (3/p)=-1, at least one root is nonsquare in F_p^*,
  so its order has the full 2-part of p−1. Thus p=3 mod4,
  and combining with (3/p)=-1 gives p=7 mod12. Conversely in
  that case v_2(L)=1, so an odd s with s²=-1 mod L exists
  exactly when all odd prime factors of L are 1 mod4.
  This follows from the standard solvability of sqrt(-1) in
  F_l, Hensel lifting and CRT. The condition p∤s is independent
  because L|p−1.

## Simultaneous certificate

The table gives each (p,L) and a solution s_0 with
s_0²=-1 mod L. The odd parts L/2 are pairwise coprime, and no
listed p divides the L of another row.

| p | L | s_0 |
|---:|---:|---:|
| 204439 | 68146 | 13577 |
| 207679 | 69226 | 11399 |
| 213847 | 71282 | 597 |
| 215959 | 71986 | 50621 |
| 218599 | 72866 | 47479 |
| 231919 | 77306 | 45259 |
| 237487 | 79162 | 6041 |
| 238039 | 79346 | 2597 |
| 244087 | 81362 | 56461 |
| 250423 | 83474 | 49307 |
| 259639 | 86546 | 6289 |
| 263119 | 87706 | 49429 |
| 264631 | 88210 | 297 |
| 267199 | 89066 | 4273 |

Impose s=s_0 mod each odd part and s=1 mod each p.
For prescribed a>=3 impose s=1+2^(a−1) mod 2^a; then
v_2(s−1)=a−1 and v_2(s+1)=1. CRT gives one progression with
all the residue and nonramification conditions.

The real anchor N_0=810000 is strictly inside every (3p,4p)
and in the hard dyadic interval (3Q/2,7Q/4) with Q=524288.
Let t=log n. These conditions, now allowing each band exponent
and the dyadic scale to vary, depend only on the real torus
coordinates (t/log 2, t/log p_1, ..., t/log p_14) mod 1.
The anchor supplies an interior point of all the desired windows.
Approximate homogeneous recurrence of the integer translates
t=log N_0+T provides arbitrarily large such T. No linear
independence claim for reciprocal logarithms is necessary.

More explicitly, let G be the closure of the integer orbit of
v=(1/log 2,1/log p_1,...). For a small neighborhood U of zero,
finitely many translates j v+U cover G by density and compactness.
The indices j may be chosen integers; let M bound their absolute
values. For every integer N, some T=N−j in [N−M,N+M] has T v in U.
By choosing U and a fixed eps>0 small enough, the whole real
log interval |t−log N_0−T|<eps is in all windows. We may take
eps<1/4 so distinct T give disjoint intervals. In the root
coordinate log s each such interval has length eps. For the
fixed CRT progression of modulus B, its harmonic weight sum 1/s
on each interval is eps/B+O(1/s_min), by integral comparison.
The errors sum absolutely over positive integer T; the recurrence
provides linearly many T up to any height in the log coordinate.
This proves the stated positive lower logarithmic proportion.

## Exact replay and limitations

Run: node Yamamura/Research/third_band_minus_one_simultaneous.js.
Hosted V8 exact integer replay: 101 eligible split candidate primes
below 500000; verified the above cluster, all orders, pairwise
coprimalities, square congruences and geometric-unit evaluations.
Independent quadratic quotient determinant checks at p=103 and
n=33489, 3294225, 402925329 (third band, e=2,3,4) give unit norm
69 modulo 103, all nonresidues. The last two are hard-quarter
degrees. These are samples of the one-prime criterion, not explicit
14-prime sample degrees; simultaneous existence is by the recurrence
argument and CRT. Numeric logs are not used in the finite cluster
certificate.

Standalone Node, Lean, cache, standard tests, verifier NOT RUN.
First formal goal: the negative-exponent geometric identity and
the split/inert 2-part restriction, then #202's normalized band
bridge and the torus compactness/CRT argument. Next: lake exe cache
get; python3 -m unittest discover -s tests; python3 scripts/verify.py.
Remaining pointwise goal: produce an admissible witness prime for
each odd square, not merely infinitely many in each dyadic stratum.
