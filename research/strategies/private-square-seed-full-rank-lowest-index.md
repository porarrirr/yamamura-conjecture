# Full private-prime rank via the lowest private squarefree index

Refs #1 (target, exploration), #63/#89/#141/#150/#156. Primary role:
mathematical research. Candidate only; no target, graph or route change.

## Exact mathematical delta

For every odd integer s>1 the class C_s=(2^(s^2)+1)/3 has an odd-valuation
prime ell which divides no C_u with positive odd u<s, conditional on the
explicit mathematical lemmas already proved as candidates in #141, #150,
#156. In particular the classes C_s for 3<=s<=Y odd have **full rank**
floor((Y-1)/2), not only asymptotically full rank. The new squarefree-seed
argument below removes *all* residual exceptions, including the ones for
which the reciprocity filters of #155/#156 might not succeed. It uses
no search or prime-distribution input. This is NOT a pointwise proof of
discriminant nonsquareness: ell need not be in an admissible band.

## 1. Elementary low-index lemma

Let s>1 be odd and squarefree. Put A=Phi_(2s)(2). The Mobius product is
A=prod_(d|s) (1+2^(s/d))^mu(d). All factors are odd. Every exponent
s/d other than 1 is at least 3, so A=3^mu(s)=3 mod 8 (3 is its own
inverse modulo 8). In particular A is nonsquare.

For any odd index m, a prime l dividing Phi_(2m)(2) is either primitive
(ord_l(2)=2m) or nonprimitive, in which case 2m=ord_l(2)*l^j with j>=1
and its valuation is exactly one (LTE and Mobius inversion, #141).
Any such nonprimitive l must be the largest prime of m: otherwise its
order is divisible by a larger prime, impossible as it divides l-1.
Thus A has at most one nonprimitive prime, the largest prime p of s,
and it occurs exactly when ord_p(2)=2s/p. If A has no nonprimitive
prime, or if p exists and p!=3 mod 8, A/p (with p=1 when absent)
is nonsquare: its residue is 3p mod 8, not 1.

Every primitive prime ell of A exceeds 2s and cannot divide s or 3.
If its valuation in A is odd, the valuation in C_s is the same,
by LTE, since ell does not divide s. If ell divides C_u, then
ord_ell(2)=2s divides 2u^2. Since s is squarefree this implies s|u.
Consequently ell is private at s, even though its order is only 2s,
not 2s^2. Also ell<=2^s+1. This last observation is the key distinction
from the high-index criterion.

## 2. Cover every squarefree seed

If the low-index criterion is inconclusive, write s=tp with p the
largest prime, p=3 mod 8 and ord_p(2)=2t. If t>1, then the top factor
B=Phi_(2s^2)(2) has no nonprimitive prime at all. Its only potential
nonprimitive prime p would require ord_p(2)=2t^2, contradicting
2t!=2t^2. By the square-root gap of #141, B is nonsquare. It therefore
has a primitive odd-valuation prime, private at s as in #141.

If t=1, the order condition forces p=3, so s=3. Directly
Phi_18(2)=57=3*19, and 19 has order 18 and odd valuation in C_3=171.
This handles the sole prime-seed exception to the low criterion.

Alternatively, to remove just the residual exception of #156, assume
s=tp with t>1 squarefree and ord_p(2)=2t^2. Then the lower index 2s
has no nonprimitive prime (its only candidate p has the wrong order).
The residue 3 mod 8 forces a primitive odd valuation immediately,
independently of p modulo any other prime. This is the simplest way
to close the remaining branch and also gives ell<=2^s+1 there.

## 3. All odd seeds and rank

For non-squarefree s, invoke the earlier candidate results explicitly:
* #141: the top cyclotomic factor is always nonsquare, and it supplies
  a private odd valuation unless the unique potential nonprimitive
  p satisfies p=1 mod 8 and ord_p(2)=2(s/p^a)^2, a=v_p(s).
* #150: that exceptional case has a private odd valuation if a>=2,
  by pairing adjacent private indices with total nonprimitive valuation 2.
* #156: if a=1 but t=s/p has a repeated prime factor q, lower the index
  from 2s^2 to 2s^2/q, preserving the half-ceilings, and use the
  #141 gap with no nonprimitive divisors.

The remaining case is squarefree, settled by Sections 1–2 above.
Thus every odd seed s>1 has a private prime. In a nonempty finite
product of the C_s classes, take the largest s. Its private prime
has odd valuation in that product, so the product cannot be a
rational square. This proves full rank, and yields the exact joint
distribution 2^(-J) for every specified quadratic character vector
at any J distinct odd seeds (quadratic reciprocity and prime number
theorem in fixed reduced arithmetic progressions). The union density
of the shifted-square witness towers of #63/#141 is therefore
1-2^(-J) with **no seed restrictions**.

The dependencies #141/#150/#156 are themselves still candidate
mathematical proofs, not verified Lean declarations. The new argument
does not use their reciprocal local filters or any numerical bound
on an exceptional p. It does not assert any specific prime in the
required band for a prescribed n=s^2: the order-2s prime may be
larger than n or too small or at the wrong leading digit. The
first unresolved target obligation is still pointwise selection
of an admissible discriminant nonsquare witness or a global proof.

## Reproduction and handoff

Python 3.13.5, standard library:
`python3 Yamamura/Research/check_private_square_seed_full_rank.py`
PASS: 401 lowest-index modular certificates, 3 top-index fallback
exact certificates, 1 small top exception; 2 large exceptional-order
controls (t,p)=(21,3529),(7,4363953127297), with exact primality by
trial division and exact order tests. The last two tests do not
construct the huge cyclotomic values; the elementary mod-8 lemma
proves the assertion symbolically. 2.56 s, 95640 KiB RSS.
These checks are not a proof of the general LTE or square-root lemmas.

Lean/lake/elan unavailable; git DNS failed. Lean/cache/standard
repository tests/verifier NOT RUN. First formal goal: for odd
squarefree s>1, Phi_(2s)(2)=3 mod 8 by the Mobius product in Z/8Z;
then LTE support, squarefree divisibility s|u^2 -> s|u, and link to
the three earlier candidate lemmas. No formal or linked graph
promotion. Next commands:
```
python3 Yamamura/Research/check_private_square_seed_full_rank.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
