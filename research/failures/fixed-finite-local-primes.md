# Obstruction to any fixed finite set of local square-class tests

Refs #1 and PR #2. Mathematical proof candidate, not Lean checked.
This rules out a uniform bounded-prime strategy, not the conjecture.

**Claim.** For any finite set S of primes, infinitely many odd square
degrees n>1 have disc(F_n) a square in Q_p for every p in S and in R.
This holds even when the local tests use the full p-adic square class,
rather than just valuation or reduction modulo p.

**Proof.** For every odd p in S, include p and all p^j-1,
1<=j<=p-2, in a least common multiple M, also including 8.
Choose n=s^2 with s=1 mod M. Impose in addition n>=max(S U {9}).
Then n=1 mod M. For any such odd p, let q be the largest p-power
at most n, m=floor(n/q) (1<=m<=p-1), and H=sum_{i=1}^m X^i/i
over F_p. As in PR #2, qF_n is p-integral and reduces to H^q.
Since p does not divide n, G_n is separable in F_p and
Res(G_n,qF_n) reduces to Res(G_n,H)^q.

We show Res(G_n,H)=1. In an algebraic closure, H has a simple
root 0 and all its nonzero roots have extension degree <=m-1<=p-2,
since H/X has degree m-1. Each nonzero root alpha therefore has
multiplicative order dividing some p^j-1 with 1<=j<=p-2.
For alpha != 0,1, n=1 mod M implies alpha^n=alpha and hence
G_n(alpha)=(alpha^n-1)/(alpha-1)=1. Also G_n(0)=1 and
G_n(1)=n=1 in F_p. The resultant with H first is lc(H)^(n-1)
times the product of these values, counting multiplicities.
This leading coefficient power is 1 since p-1 divides M.
Swapping the two arguments changes no sign since n-1 is even.
Thus the normalized discriminant n Res(G_n,qF_n) is a p-adic
unit congruent to 1 mod p; the removed q^(n-1) is a rational
square. Hensel's lemma gives a square in Q_p. This establishes
the assertion at each odd prime in S, without assuming any
conjecture or any analytic prime distribution statement.

For p=2, use the dyadic formula in the accompanying strategy note.
For every sufficiently large integer k the open interval
(sqrt(3/2)*2^k, sqrt(7/4)*2^k) has length > M and hence contains
an integer s=1 mod M. Then n=s^2 is in the third dyadic range
for a=2^(2k), and n=1 mod 8 gives D=1 mod 8. The odd-unit
criterion gives a square in Q_2. The intervals for distinct k
are disjoint, so there are infinitely many such n.

At the real place, for n=1 mod 4 the discriminant is positive:
the nontrivial n-th roots of unity come in non-real conjugate
pairs, and their F_n values are nonzero. For the constructed n,
nonzero already follows from the odd normalized resultant at 2.
Equation (2) of Cullinan–Gajek-Leonard then yields a positive
product of squared absolute values. Thus the real square-class
test cannot help either.

**Consequence.** No absolute bound P can guarantee a prime
p<=P at which disc(F_n) is nonsquare for all n. For any fixed
P choose S to include all primes <=P. This answers the bounded
prime question posed in PR #2 negatively. It does not bound the
first witness as a function of n, nor preclude an adaptive or
unbounded prime strategy. In particular the finite observed
maximum witness prime 73 is not a uniform bound. A complete
proof must use additional global structure or degree-dependent
local witnesses.

**Verification:** algebraic proof candidate only. The abstract sparse
cyclic mod-8 matrix expansion in the strategy note is now Lean-verified,
but the exact opposite-pair count is not. The first remaining formal
obligation here is the resultant identity with H/X roots in finite
extensions, followed by the monic-resultant multiplication determinant
and CRT connection. No selected route is changed.
