# 43-adic linear singular orbit parity

Refs #1 (target, exploration), #151, #97, #101, #107. Primary role: mathematical research.
Status: mathematical proof candidate with exact Python certificates; not Lean-verified.
No change to Target, graph, status, or selected route.

## Claim and proof

Let p=43, n odd, p not dividing n, e=floor(log_p n)>=2, m=floor(n/p^e),
A=p^e F_n, G_n=(X^n-1)/(X-1), and H_m=sum_{j=1}^m X^j/j over F_p.
Since F_n'=G_n and the leading coefficient is 1/n,
v_p(disc F_n)=v_p(Res(G_n,A))-e(n-1).
The sign and n factor do not affect the valuation (p does not divide n).
All roots of G_n lift uniquely to unramified roots of unity because p does not divide n.
For a residue orbit of degree d, the valuations of A on its d lifts are equal
and integral. Thus even-degree orbits contribute even parity. Nonzeros of H_m
contribute zero: A mod p=H_m(X)^(p^e), by retaining just the terms
whose denominator has valuation e. An odd-degree factor contributes only if
its exact multiplicative order divides n (and it is not X or X-1).
Multiplicity in H_m does not multiply its contribution, since G_n is separable.

The finite-field certificate enumerates all 42 bands, checks factor products
and Rabin irreducibility tests, and tests odd order using X^((43^d-1)/2)=1
in the factor field (43^d=3 mod 4 for odd d). The following are precisely the
bands with a nonidentity linear odd-order zero, listing residues and orders.
All other odd-degree odd-order zeros in these 17 bands are the single cubic
in each of m=6,16,22, of respective orders 13251=21*631,
39753=63*631, 5679=9*631. They are absent when 631 does not divide n.
Other bands containing nonlinear odd-degree orbits are not classified here.

| m | r (order) |
|--|--|
|2|41 (7)|
|3|31 (21)|
|5|31 (21)|
|6|17 (21)|
|8|36 (3), 24 (21)|
|10|13 (21)|
|11|36 (3), 9 (21)|
|13|14 (21)|
|16|40 (21)|
|22|16 (7)|
|28|15 (21), 35 (7)|
|29|31 (21)|
|34|15 (21)|
|35|16 (7)|
|36|17 (21)|
|37|9 (21)|
|39|31 (21)|

For a linear root r let z be its Teichmueller lift. For any 2<=h<=e, put
K=floor(n/p^(e-h+1)). Splitting the original sum by exact denominator valuation gives
A(z) = sum_{i=0}^{h-1} p^i sum_{1<=j<=floor(K/p^(h-1-i)), p not dividing j} z^j/j (mod p^h).
Indeed z^p=z and terms of valuation >=h, including p^e, vanish. The lift
z modulo p^k is r^(p^(k-1)) modulo p^k. For each inner sum modulo p^k,
the sequence has period ord(r)*p^k. Its complete-period sum vanishes:
CRT separates j mod p^k and j mod ord(r), and the latter geometric sum is
zero because z-1 is a unit. This permits exact prefix evaluation.

Starting from the leading digit m, recursively test all 43 child digits of
every zero prefix, up to h=6. The first nonzero test at h gives exact
valuation h-1. For e>=6 the resulting trees classify every linear orbit
except precisely the following three surviving prefixes (digits after m):

* (m,r)=(8,24): (37,37,7,25,26).
* (13,14): (3,9,17,17,1).
* (35,16): (3,9,29,21,2).

The complete tree is printed by the script. It closes 17 of 20 band/root
pairs; each remaining pair has exactly one zero prefix modulo p^6.
For any of the listed bands, provided the cubic is absent where relevant,
sum the exact valuations of the activated linear roots (orders dividing n)
and reduce modulo 2. If all activated roots exit the tree and the sum is
odd, disc F_n is nonsquare in Q_p, hence in Q. This is a sufficient
certificate, not a claim that even parity gives a local square.

## Infinite odd-square families

In bands 10,34,36,39 the only odd-degree odd-order nonidentity factor
is a linear factor of order 21 and all 43 second digits give valuation
exactly 1. Thus for each m in {10,34,36,39}, any odd s with 21|s,
43 not dividing s, e>=2, m*43^e<=s^2<(m+1)*43^e satisfies
v_43(disc F_(s^2))=1-e(s^2-1), odd.
For m=34 the interval ratio 35/34<7/6. Irrationality of log_2(43)
follows from unique prime factorization; density of its integer multiples
mod 1 gives infinitely many e for which the whole band is in the third
dyadic quarter [3Q/2,7Q/4), Q a power of 2. The interval of square roots
has length tending to infinity, so it contains odd multiples of 21
not divisible by 43. This proves an infinite family in the hard quarter
without an independence assumption on logarithms.

Exact examples in the third dyadic quarter:
s=463617, n=214940722689 (m=34);
s=470379, n=221256403641 (m=35, second digit 0);
s=113519, n=12886563361 (m=2, second digit 1).
All have e=6 and odd valuation by the same certificate. These examples
are not asserted to be newly covered by all other PRs.

## Reproduction and limitations

Run python3 Yamamura/Research/check_p43_odd_orbit_lifting.py.
Local Python 3.13 / SymPy 1.14.0: PASS, all 42 factorizations and
irreducibility checks, 2623 child-prefix tests, 52 independent direct
coefficient sum comparisons modulo p^2, three hard-quarter examples.
Measured 7.66 seconds, 129692 KiB maximum resident memory for local
script (the submitted version only omits an unused import).
Lean/lake/elan unavailable; cache, project unit tests, and verifier not run.
No Lean declaration or graph edge is claimed.

First remaining mathematical goal: lift the three nonlinear cubic
orbits in bands 6,16,22 and determine parity on the three surviving
linear prefixes. More importantly, pointwise coverage of all odd squares
by a varying prime is still open; this is a local exact reduction, not
a complete proof. First formal goal: prove the displayed digit-layer
congruence in a finite residue ring for Teichmueller roots, then the
period sum and finite certificates. Next commands:
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
