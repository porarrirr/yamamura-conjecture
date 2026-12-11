# Growing dyadic orientation cutoff for mixed square degrees

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7629063000)),
#465, #476, #502, #659. Mathematical research, exploration.
The target, endpoint, proof graph and workflows are unchanged.

Let q be any odd prime, a ≥ 1, m > 1 an odd square prime to q,
and n = q^(2a)m in strict Q3. Write M for the largest power of two
≤ n, so 3M/2 ≤ n < 7M/4. Put r = ceil(log₂ m), R = 2^r and
E = Q(√q*) with q* = (−1)^((q−1)/2)q. For the actual polynomial
F_n = 1 + sum(X^k/k, k=1..n), let T be the product over conductors
d | n with q | d of the relative norms to E of
L F_n(ζ_d) ζ_d^(−M), where L=lcm(1,…,n).
There is a unique quadratic subfield E in Q(ζ_q), and embeddings
above it are aligned throughout the product. The twists have odd
order and are squares; no critical factor in this packet is removed.
Set δ = √q*, ω = (1+δ)/2, and write T = A + Bω in its integral basis.

**Growing cutoff.** B ≡ 0 mod 2^r. In fact at each q-power layer,
after combining all m roots, its individual relative product is
rational modulo 2^r. This conclusion does not assume square norms
or restrict to q ≡ 7 mod 8.

**Exact first possible digit.** The following indicators are for
exact inequalities on integers, not rounded real tests:

    B / 2^r mod 2 =
      1 + [m M ≤ R(n−M)] + [4m < 3R] + [2m M ≤ R(n−M/2)] mod 2.

In particular if 4m ≥ 3R the coefficient has v₂(B)=r.
The digit comes entirely from the q-layer; at every higher
q-power layer the product is rational even modulo 2^(r+1).
The condition r ≥ 3 used below follows from m being an odd square
greater than one. For example, at the same actual degree n=441
the q=3 packet first distinguishes its two projections at bit 6,
whereas the q=7 packet still agrees at its first eligible bit 4.
At n=3249 the q=19 and q=3 packets give 1 and 0 respectively
at their first eligible bits 4 and 9.

## Proof: integer frequency capacity

Work 2-locally with U(X)=M F_n(X) X^(−M). The odd scalar L/M
restores the integral definition. Since n ≥ 9m and 2^(r−1)<m,
M is divisible by 2^(r+1). When computing modulo 2^h for
1≤h≤r+1, discard the constant of F_n and every term of U
with valuation ≥ h. Write Y=X^(M/2^(h−1)).
Shell s, for 1≤s<h, consists of the terms indexed by odd j
with 1≤j≤n/ (M/2^s); their coefficients are 2^s/j and
their powers of X are M(j/2^s−1). The only valuation-zero term
is 1. The physical absolute frequency divided by M in shell s
is at most 1−2^(−s): the largest positive frequency is strictly
below 3/4, with shell 1 and 2 checked directly. Also every such
absolute frequency is at most s/2, by the explicit shell-1
bound 1/2 and by 1−2^(−s)<1 for s≥2.

For a fixed q-power root z, take the product U(zη) over all
η^m=1. Before substituting z, form H_m(Y) by taking the product
of all the truncated Laurent inputs in Y, with Y replaced by
Yξ for all ξ^m=1. The substitution η↦η^(M/2^(h−1)) permutes
the m roots. The coefficients are fixed by Galois on ξ, so are
rational and 2-integral. Since replacing Y by Yξ permutes the
factors, all frequencies in H_m are multiples of m.

In a term of valuation cost ≤ h−1, pick an occurrence of its
largest shell s and put k=h−1−s. Express its frequency in units
M/2^s, making it an integer w up to sign. Because m is odd,
if the original frequency was a multiple of m so is w.
The distinguished shell contributes absolute radius at most 2^s−1;
the remaining shells have cost ≤ k and combined radius ≤ k·2^(s−1).
Thus 2|w|+2 ≤ (2+k)2^s. Since k+2≤2·2^k,
|w| < 2^(h−1), excluding every nonzero multiple of m when h≤r.
This holds before raising to any relative norm, and gives the
growing cutoff. The same argument works for any relative
projection of the packet, not only the quadratic one.

## Proof: the first digit and the higher-layer trace

Now h=r+1. If s≤r−2 then k≥2 and k+2≤2^k,
so |w| < 2^(r−1)<m. At s=r there is one term. In units
M/R its two eligible signed frequencies are −m (always) and
+m precisely if m M ≤ R(n−M). The coefficient divided by 2^r
at either frequency is odd: the orbit sum is m times the
odd part of the harmonic coefficient.

At s=r−1 a single term is too short, so the only occurrence
that can survive combines one shell r−1 term and one shell 1
term. In units M/2^(r−1) their magnitude must be m, since the
maximum is less than 2m. Opposite signs cannot reach this
magnitude. The negative choice exists if 4m < 3R
(the strict upper endpoint is impossible for odd m).
The positive choice exists if 2m M ≤ R(n−M/2).
For either choice a product may use two different factors
of H_m, but not one factor twice. For input frequencies u,v
(within a common unit), neither divisible by m and with u+v
divisible by m, the ordered sum over distinct factors is
0−m=−m: subtract the diagonal from the product of the
two separate root sums. Since the shells are distinct (r≥3),
there is no division by two. Both terms therefore have odd
coefficient after dividing by 2^r. In the top variable Y the
actual resulting frequencies are ±2m. No other choice remains.

For the layer j, fix a primitive q^j-th root z and multiply
H_m evaluated at its twists by the q^j-unit exponents in the
quadratic subgroup. The product of m roots over all those
exponents accounts exactly once for every root of conductor
q^j e, e | m, in the relevant quadratic label. The constant
term of H_m is odd (it is 1 mod 2). Keeping only one term of
valuation r in this relative product yields the corresponding
traces, with unit weights all equal to 1 mod 2. Every surviving
nonconstant exponent is prime to q: it is ±m or ±2m, times
the power-of-two twist. At j≥2 the last q-kernel makes its trace
zero by a geometric sum. At j=1 the difference between the
two quadratic traces is the quadratic Gauss sum times a sign,
namely ±δ, so its coefficient in (T−conj(T))/δ is odd. Even
when E is inert at 2 this computes the integral-basis
coefficient, because δ is a unit at 2. Multiplying all layers
and restoring the common odd scalar preserves that first
difference. This proves the indicator formula.

## Sharpness at every sufficiently large scale

This is not only a finite list. Fix q=3 and a=1. For every
r≥17 choose odd t prime to 3 with (3/4)R ≤ t² < (7/9)R.
The interval for t has length
(√(7/9)−√(3/4))√R > √R/72 > 4;
the allowed t have successive gaps at most 4.
Then m=t², n=9m, M=4R. Thus n is strict Q3 and v₂(B)=r.
For the same r use instead (2/3)R ≤ t² < (3/4)R.
This root interval is longer, still gives M=4R and strict Q3,
and has all optional bits zero except the negative next-shell
bit, so v₂(B)≥r+1 (including B=0). Consequently commensurate
cofactors in the same Q3 degree block can either expose a
quadratic orientation at the first eligible depth or suppress
that digit as well. This gives a sharp bound for the orientation
calculation, not new coverage of rational nonsquareness.

## Scope and reproduction

A first nonrational digit is not a nonsquare local class.
In fact the cutoff implies T is an odd rational scalar times a
square in E tensor Q₂, since the quotient by that scalar lies in
1+8O_E at each dyadic place. In particular both the label ratio
and the whole q-containing rational norm are dyadic squares. This is a quantitative obstruction
to recovering mixed orientation from any fixed number of
low digits, not a full discriminant witness. Moreover the
q-free packet has not been included in T. Its norm valuation
can cancel valuations in this packet. The first open step
is to use additional information that retains a rationally
uncancelled odd valuation or an actual full nonsquare unit
for each prescribed mixed square.

Replay:

    python3 Yamamura/Research/check_mixed_dyadic_frequency.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The Python 3.12.16 / FLINT 0.9.0 / SymPy 1.14 exact replay
directly forms both cyclotomic residue products modulo 2^(r+1)
on 12 actual strict-Q3 packets (19 total layers), without using
the two-shell prediction in the product. For the smaller
degrees it also rebuilds the normalized terms from every
denominator directly. The independent integer enumeration
checks 20,873 potentially surviving odd-frequency bounds.
Lean checks the integer capacity and first-shell arithmetic
and exact anchors; the Laurent norm and Gaussian trace
arguments are the written proof.
