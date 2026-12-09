# Private square seeds: remove repeated cofactors and add six local filters

Refs #1 (target, exploration), #63/#89/#141/#150. Primary role:
mathematical research. All statements are proof candidates, not formal
or linked nodes. No change to Target, graph or active route.

## Exact delta

For odd s>1 let C_s=(2^(s²)+1)/3. A private prime means an odd
valuation in C_s and no divisibility of C_u for positive odd u<s.
Combining the cyclotomic square-root gap of #141 and the adjacent
factor argument of #150 with the reductions below, a private prime
exists except possibly for squarefree s=t p, where t>1 is
squarefree, p is prime, ord_p(2)=2t², p=1 mod 8, and p is a
nonzero quadratic residue modulo every prime in {3,5,7,13,17,31}.
In particular the explicit exceptional conditions
(t,p)=(7,4363953127297),(21,3529),(9,135433),(9,272010961)
are all resolved by the new filters (or repeated-cofactor argument).
These are auxiliary squareclass-independence results, NOT claims
that these primes are admissible local witnesses for degree s².

## 1. Lowering a repeated cofactor exponent

As in #141, an odd prime l can divide Phi_N(2) only when
N=ord_l(2) or N=ord_l(2) l^j (j>=1); in the latter case its
valuation is exactly 1. This follows by Möbius inversion of LTE
for 2^N-1. In the top factor N=2s² a nonprimitive divisor p must
be the largest prime of s, with s=t p^a and ord_p(2)=2t².
If p is not 1 mod 8, the top factor divided by p is nonsquare
because Phi_(2s²)(2)=1 mod 8. #141 proves that the top factor
itself is always nonsquare. #150 handles a>=2.

Here is a different reduction that works for any a>=1 if some
prime q|t has v_q(t)>=2. Set m=s²/q, r=rad(s). Then
Phi_(2m)(2)=Phi_(2r)(2^(m/r)), with m/r>=r because
s²/r² contains q². The nonsquareness lemma of #141 therefore
applies with the original radical r and the decreased exponent.
There is NO nonprimitive divisor of this factor:
- any such l divides m, hence l|s;
- if l<p, then ord_l(2) would be divisible by p^(2a)>l-1;
- if l=p, then it would be 2t²/q, not the given order 2t².

Consequently a prime l occurs with odd valuation and exact
order 2m. It exceeds p, because 2m>=2p^(2a). Thus it cannot
occur nonprimitively at another factor of 2^(s²)+1.
Moreover m|u² implies s|u, since decreasing the even exponent
2v_q(s) by one leaves its half-ceiling unchanged. This l is
private. This removes every remaining non-squarefree cofactor,
without computing any huge cyclotomic value.

## 2. Uniform six-prime filters

For every odd s with at least two distinct prime factors,
V=Phi_(2s²)(2) is a nonzero square modulo each of
3,5,7,13,17,31.

At 3, V=Phi_(s²)(-2)=Phi_(s²)(1)=1 mod 3, since s² is not a
prime power (the value at 1 follows from the cyclotomic product).

For the other primes use the exact product
V=prod_(d|rad(s)) (1+2^(s²/d))^mu(d).
All exponents A=s²/d are odd. None of the factors vanish at
5,7,13,17,31: the orders of 2 there are respectively 4,3,12,8,5.
The following finite character tables are for odd A:
- 5: minus the character mod 4.
- 7: +1 if 3|A, otherwise -1.
- 13: if 3 does not divide A, the character mod 3; otherwise
  the character mod 4 of A/3.
- 17: minus the quadratic character (2/A) (sign + on A=±3 mod 8).
- 31: +1 if 5|A, otherwise minus the character mod 5.

For 7, 13 and 31 the divisibility condition is constant over all
d because s² retains a positive exponent of any prime dividing
s after division by its radical. In the 13 case with 3|s,
A/3=(s²/3)/d is odd, and the character mod 4 is multiplicative
even when d contains 3. In all nonconstant cases the sign is
a fixed constant times a product of individual signs indexed
by prime divisors selected in d. The product over all subsets
is +1: the fixed sign occurs 2^k times, each individual sign
2^(k-1) times, k>=2. The Möbius sign does not matter for a
quadratic character. This proves all six assertions.

When the top factor has nonprimitive p, p>31 or else p cannot
be 1 mod 8 with order 2t², t>1: for t>=5 it is >=51;
for t=3 it is a prime divisor of Phi_18(2)=57, neither
3 nor 19 is 1 mod 8. Thus if any of the six characters of p
is -1, V/p is a nonzero nonsquare modulo that prime. Since its
only prime divisors are primitive, an odd valuation follows.
This gives the claimed simultaneous necessary conditions.

More generally, if ell != p is an odd prime, P(Z)=Phi_(2t²)(Z),
P(2^p) != 0 mod ell, and p=±1 mod ord_ell(2), then
Phi_(2t²p²)(2)=P(2^(p²))/P(2^p) has square character mod ell.
For +1 the two arguments agree; for -1 reciprocity of the
even-degree P changes the quotient only by a square.
Hence any such ell with (p/ell)=-1 excludes the top-factor
exception. The denominator hypothesis matters.

## 3. Additional explicit gap test even for squarefree cofactors

For squarefree s=t p in the remaining class choose any q|t and
m=s²/q. Again there are no nonprimitive primes in Phi_(2m)(2).
Here r=s, X=2^(s/q), D=phi(s)/2, B=D+v_2(D!), L=min prime
divisor of s, T=2^omega(s), k=s/q. The argument of #141 in fact
gives nonsquareness whenever

  2 L k >= 2 L (B+T) + L² + 2(D+1).

Indeed its reciprocal square-root approximation has exact
denominator 2^B. On rho=1-1/(2L), the product bound on the
analytic square root is 2^(L/2+T-1). Since rho^L>1/2 and
rho X>2, the tail at 1/X after multiplication by X^D is
strictly less than 2^(L/2+T+(D+1)/L-k). The displayed integer
inequality pays the denominator. Privacy is unchanged by
the lowered exponent. This is an optional additional filter,
not asserted for every squarefree s.

## Verification, limitation, handoff

Python 3.13.5, standard library only:
python3 Yamamura/Research/check_private_seed_filters.py
PASS: 300 finite-table entries, 474 exact local controls
(s odd 3..301 with at least two prime divisors), 11 exact
lowered-index nonsquare/half-ceiling controls (s<=201),
four actual exceptional pairs with primality by trial division,
exact multiplicative order and modular witnesses.
Measured local time 1.05s; peak RSS 96400 KiB.

No Lean/lake/elan installed in the execution environment.
Lean/cache/repository tests/verifier NOT RUN. First unresolved
formal goal: LTE cyclotomic valuation support, then lowering
an even index exponent preserves its half-ceiling; separately
the finite character tables and subset product. Next:
lake exe cache get
python3 Yamamura/Research/check_private_seed_filters.py
python3 -m unittest discover -s tests
python3 scripts/verify.py

The pointwise discriminant obstacle is NOT discharged. The
private prime can exceed the degree and need not lie in an
admissible band. The residual auxiliary question is whether
the filtered squarefree exceptions have primitive odd
valuation at some private index. The principal mathematical
obligation remains pointwise nonsquareness for arbitrary n,
not just independence or density of witness families.
