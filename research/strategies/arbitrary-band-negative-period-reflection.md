# Arbitrary-band signed-period reflection

Role: mathematical research; issue #1, node target, exploration. Scope comment
https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541676902.
Related #151, #174, #202, #211. The latter treats simultaneous third-band
minus-one witnesses. Here the delta is an exact all-band reflection, including
repeated and identity roots, and balanced signs on every unit square residue
class, with higher-band examples. No selected-route or graph changes.

## Exact reflection (candidate proof)

Let p be an odd prime, 1<=m<p, and work in F_p and its algebraic closure.
Write G_j=1+X+...+X^(j-1), H_m=sum_{i=1}^m X^i/i, B_m=H_m/X.
Let t be the multiplicity of 1 in B_m, and L any common multiple of the
multiplicative orders of its nonidentity roots (counting roots with their
multiplicities in products). All roots are nonzero because B_m(0)=1.
Set T_j=Res(G_j,H_m).

For positive odd integers n,k with n=-k mod L, and with p not dividing k if
t>0, the following is an exact identity in F_p, not just a character:

    T_n = (-1)^t m^(-n) (n/k)^t T_k.

When t=0 omit the ratio, including when p divides k. The identity also
holds when either resultant vanishes. Indeed G_j(0)=1, and swapping
resultants has sign +1 since j-1 is even. Thus

    T_j = m^(-(j-1)) product_{B_m(beta)=0} G_j(beta).

For beta!=1, G_n(beta)= - beta^(-k) G_k(beta), by beta^n=beta^(-k).
For beta=1, G_j(1)=j. Vieta gives product beta=(-1)^(m-1)m,
including multiplicities. Consequently the nonidentity product of the
reflection factors is (-1)^(m-1-t) [(-1)^(m-1)m]^(-k)
= (-1)^t m^(-k), since k is odd. Multiply the leading coefficient
ratio m^(-(n-k)) and the identity-root factor. No division by T_k,
no simple-root assumption, and no assumption p does not divide n
is needed for this identity.

## Transfer to actual discriminant

For odd square n=s^2 and q=p^e, e>=1, in a band m q<=n<(m+1)q, q F_n is
p-integral and reduces to H_m(X)^q. This follows by isolating exactly the
denominators divisible by q; all others vanish modulo p after scaling.
The resultant R=Res(G_n,q F_n) is p-integral with R mod p=T_n^q, including
ramified and repeated factors in G_n. The discriminant formula is

    disc(F_n)=n q^(-(n-1)) R.

Its sign is positive for odd square n. The rational prefactor is literally
a rational square since n=s^2 and n-1 is even. If T_n has character -1,
R is a p-adic unit with nonsquare residue (q odd), proving nonsquareness
of the actual discriminant. This remains true even for p|s. If T_n=0,
no conclusion is drawn. Use the published alternating containment and
#117/#151/#202 as the subsequent formal bridge.

In particular, if t=0 and n=-1 mod L, T_1=1, so T_n=m^(-n).
The local obstruction is precisely (m/p)=-1 under these hypotheses.
For t>0, k=1, the corrected character for square n with p not dividing n
is ((-1)^t m/p). If p|n and t>0, T_n=0: this is not a certificate.

## Balanced unit-square sign theorem

Suppose t=0, L is even, -1 is a square modulo L, and (m/p)=-1.
For a unit root residue s mod L, G_(s^2)(beta) is nonzero for each
nonidentity beta: its order >1 divides L and is coprime to s^2.
Thus the resultant character is nonzero. It depends only on s mod L:
the geometric values are periodic modulo L and the leading coefficient
factor is a square for odd exponents.

Choose a unit u with u^2=-1 mod L. The bijection s -> u*s on units
takes s^2 to -s^2. Reflection gives opposite signs for the two
positive odd square representatives. Therefore exactly phi(L)/2
unit root residue classes are witnesses, and exactly half the distinct
unit square residue classes are witnesses. This does not assert that
every square root is a unit mod L, or that every band is admissible.
For each fixed p,m satisfying the hypotheses, each sufficiently large
band e contains odd square degrees from all these classes: the square-root
interval length is asymptotic to
(sqrt(m+1)-sqrt(m)) p^(e/2). Among all integer roots in that interval the
witness classes have asymptotic proportion phi(L)/(2L). Other residue
classes may supply additional witnesses.

## Exact higher-band examples

Each polynomial B_m splits into m-1 distinct nonidentity roots at the
following primes. Use L=p-1; -1 is a square mod L. All have (m/p)=-1.
The replay checks these conditions, every unit root residue, the exact
resultant at the listed squares, and the band restrictions.

| p | m | L | negative classes | hard-quarter square (unramified at p) | hard-quarter square (ramified at p) |
|---:|---:|---:|---:|---:|---:|
|347|7|346|86|893025|107528247225|
|587|5|586|146|1760929|216368847486313201|
|1283|5|1282|320|13550563469881|15322785711489|
|9587|6|9586|2396|54043881242613201|487879629628342702921|
|11987|5|11986|2760|840710025|120800084152194225|

The hard quarter means 3*2^a/2 <= n < 7*2^a/4, where 2^a<=n<2^(a+1).
Each listed degree has n=-1 mod L. The proof yields infinite families in
these higher bands, not merely these finite samples.

For simultaneous witnesses, p=347 band 7 at e=13 and p=587 band 5 at e=12
have nonempty intersection with hard quarter a=112. The exact root
s=91477357283463593 is in the intersection and satisfies s=90399 mod
101378 (93 mod 346, 155 mod 586); its square is
8368106895566449667079010556469649. Both normalized resultants have
character -1. This implies infinitely many simultaneous hard-quarter
degrees in this root progression without assuming any independence of
reciprocal logarithms: choose a strict interior real point of the three
band intervals. By simultaneous Dirichlet approximation there are
unbounded integers j such that j log(2)/log(347) and
j log(2)/log(587) are both arbitrarily close to integers. (If a bounded
exact return exists, take its multiples.) Scale the interior point by
2^j and increase the two band exponents by the nearest integers. The
strict margins persist, and the common interval contains a fixed
relative-width subinterval. Its square-root interval grows without bound,
so contains roots in the same CRT progression. This proves existence,
not a uniform pointwise prime-selection result.

## Verification and handoff

Local exact arithmetic Python 3.13.5 / SymPy 1.14.0:
11416 unit-residue reflection checks; 406 independent exact low-degree
resultant identities (54 repeated-root, 46 identity-root, 28 zero cases;
categories overlap); 25 full normalized coefficient/resultant controls;
ten explicit hard-quarter certificates and one simultaneous anchor.
12.42 s, peak RSS 131700 KiB. Replay:

    python3 Yamamura/Research/check_negative_period_reflection.py

Lean/lake absent and git ls-remote failed DNS. Cache, Lean candidate,
repository unit tests, verify.py, fresh checkout NOT RUN. The elementary
field identity is an unchecked Lean candidate in NegativePeriodReflection.lean.
First goal: compile geometric_reflection, then prove the multiset resultant
product and Vieta factor with the identity-root correction (including zeros).
Next compose with #202 and #151; after checkout:

    lake exe cache get
    lake env lean Yamamura/Research/NegativePeriodReflection.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining essential obstacle: for every unresolved odd square, find an
admissible band with nonsquare unit or odd valuation. The reflection
balances characters only in specified residue classes; it cannot force
the required prime and band at an arbitrary fixed degree. No complete
proof or refutation, no target/route/graph promotion.
