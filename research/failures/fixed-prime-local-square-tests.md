# Obstruction to fixed finite sets of local square tests

Refs #1 and #2; companion to ../strategies/two-adic-square-class.md. Prose proof candidate; the abstract mod-8 determinant/cyclic-shift foundations are Lean verified, but this obstruction argument is not. The claim concerns a proof strategy, not a counterexample to Yamamura's conjecture.

**Claim.** For every finite set S of rational primes, there are infinitely many odd square degrees n>1 for which disc(F_n) is a nonzero square in Q_p for every p in S. In particular no fixed finite set of primes, even including 2, gives a nonsquare witness for every degree. This is stronger than failure of a fixed set of modular tests.

Proof. Enlarge S to contain 2. By simultaneous Dirichlet approximation, there exist arbitrarily large positive integers a and integers b_p for all odd p in S with |a log(2)/log(p)-b_p| as small as desired. For completeness, pigeonhole the fractional parts of k(log(2)/log(p)) for 0<=k<=M^r into M^r equal boxes of side 1/M, where r is the number of odd primes. Differences give a positive a and nearest integers with errors <1/M. If the a's are bounded along M going to infinity, some positive a gives exact integer coordinates, and all its positive multiples work; otherwise an unbounded subsequence works. If r=0 take any a.

Choose the fixed error tolerance small enough that each p^b_p lies between 0.9*2^a and 1.1*2^a. Put Q=2^a. For large a the interval (1.55 Q,1.65 Q) contains an odd square n, since its square-root interval grows in length without bound. Then n lies between 3Q/2 and 7Q/4, and for each odd p in S,

    p^b_p < n < 2 p^b_p <= p^(b_p+1).

The last inequality is strict for odd p. Thus q=p^b_p is the largest p-power <= n and floor(n/q)=1. As a grows we have b_p>=1. Over Z_(p), q F_n is integral and reduces to X^q modulo p: the only index 1<=k<=n with v_p(k)=b_p is q. The resultant R_p=Res(G_n,q F_n) therefore reduces to Res(G_n,X)^q=1 modulo p, as n is odd. The identity disc(F_n)=n q^(-(n-1)) R_p for n=1 mod 4 now shows that disc(F_n) is a square in Q_p: the prefactor is a rational square because n is a square and n-1 is even, and the unit R_p congruent to 1 modulo odd p is a p-adic square by Hensel's lemma.

At p=2 the companion dyadic formula gives R_2=1 mod 8. This unit is a square in Q_2; again the prefactor is a rational square. All degrees are unbounded by construction. This proves the claim.

Consequence: even computing exact valuations and units at a fixed finite set cannot complete the global nonsquareness argument. The failure does not rule out an n-dependent prime set, a growing bound, or a global arithmetic proof. The first unresolved mathematical goal is to produce a prime outside such a fixed set for every remaining degree, or prove nonsquareness by a genuinely global argument. The numerical success of #2 up to 10001 is consistent with this obstruction. No fixed explicit threshold is implied, and no global counterexample is claimed.
