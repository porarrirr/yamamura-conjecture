# Odd-prime-only square-degree extension

Refs #1 (target/exploration), #166 (factorwise compression), #52 and #151. Primary role: refutation research / exact finite search. No Target, graph, route or Result changes.

## Exact claim and scope

For each of the 2,000,000 odd integers s in [30000003,34000001], n=s^2 has an odd prime p<=181 for which the normalized resultant below is a nonzero quadratic nonresidue in F_p. Hence disc(F_n) is not a rational square. This is a computational certificate candidate, not a Lean-verified theorem. Unlike #166, no degree in this interval is skipped on the basis of a dyadic formula; this extension is independent of the dyadic formula. Earlier intervals in #166 were not independently rerun here.

## Proof of the test

For n an odd square let q=p^e be the largest p-power <=n, m=floor(n/q), n=p^a d, p not dividing d. Write G_j=(X^j-1)/(X-1). The derivative of F_n is G_n, and disc(F_n)=n q^{-(n-1)} Res(G_n,q F_n), with square prefactor (n=1 mod 8). The reduction of q F_n is H_m(X)^q for e>=1, with H_m=sum_{j=1}^m X^j/j; if e=0 use H=F_n mod p instead. For e>=1 every surviving coefficient comes from an index jq. In F_p[X], G_n=(X-1)^(p^a-1) G_d^(p^a). Thus if a>0 and H(1)=0 the normalized resultant is zero; otherwise reduction is Res(G_d,H) since p-powering fixes F_p and every nonzero H(1) raised to p^a-1 is 1. In the scaled case remove X from H, as Res(G_d,X)=1 for odd d.

For h=c product f_i^b_i (monic factors), the leading scalar c^(d-1) is a square. Reciprocity is sign-free since d-1 is even, and monic f_i gives Res(f_i,G_d)=Res(f_i,G_d mod f_i). A zero factor forces zero even when its multiplicity is even. For an unsplit nonmonic h use the leading-coefficient correction lc(h)^(d-1-deg B), B=G_d mod h. Since d-1 is even the implemented Legendre correction is chi(lc(h))^deg B. This is the #166 method, with an independent local implementation and no dyadic skip. Binary geometric-sum doubling computes both X^d and G_d modulo each factor. A cached period is accepted only after checking X^L=1 and G_L=0; otherwise binary doubling is used. All supplied factors are multiplied back exactly, so the certificate does not depend on a claim of irreducibility. Singular resultants remain undecided, never counted as witnesses.

A nonzero nonresidue of an integral normalized resultant cannot be a square in Q_p and therefore cannot be a rational square. The published alternating containment then implies S_n for the tested degrees, pending formal integration (#117/#143). No claim that every singular local resultant is square.

## Reproduction and results

Python 3.13.5, SymPy 1.14.0, GCC 14.2.0. Run from the repository root:
```
python3 Yamamura/Research/make_odd_only_square_factors.py > /tmp/odd-factors.txt
g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/odd_only_square_sieve.cpp -o /tmp/odd-sieve
/tmp/odd-sieve 30000003 32000001 257 /tmp/odd-factors.txt
/tmp/odd-sieve 32000003 34000001 257 /tmp/odd-factors.txt
python3 Yamamura/Research/check_odd_only_square_witnesses.py
```

| inclusive odd-root interval | count | survivors | largest witness prime | time | RSS KiB |
|---|---:|---:|---:|---:|---:|
|30000003..32000001|1000000|0|181|20.86 s|5952|
|32000003..34000001|1000000|0|173|21.10 s|5948|

Each completed run independently checks 663 full quotient determinant controls (39 odd n from 3 to 79 for every odd prime <=61), all matching, 1326 total comparisons including repeated controls. No NDEBUG. Seven independent direct resultant checks without factor caches (s,n,p,m,residue):
```
31476181 990749970344761 139 137 88
31208129 973947315680641 149 89 87
31413031 986778516606961 181 28 103
33512879 1123113058868641 149 102 134
33455311 1119257834106721 151 94 14
33994759 1155643639468081 163 61 31
33319705 1110202741287025 173 41 50
```
Euler criterion is -1 in all seven checks. The last survivor in the first interval is s=31413031 at p=181; in the second s=33319705 at p=173. These are largest *first nonzero nonresidue* witness primes in the respective scans, not least primes at which the true p-adic discriminant is nonsquare (singular cases were not lifted). Degree interval endpoints 900000180000009 and 1156000068000001; only odd squares are tested. Combining with #166's earlier reported coverage (which uses dyadic skip) extends the reported square-degree range to 1156000068000001, not a continuous integer-degree claim.

## Handoff

Local source transcribed into branch; fresh checkout replay not run because git ls-remote failed DNS. Lean/lake/elan unavailable. Lean 4.36.0, cache, repository tests and scripts/verify.py NOT RUN. First unresolved formal goal: establish the normalized resultant reduction with p^a multiplicities including the zero-at-one case and connect to #151; then verify monic factor product, Euclidean resultant correction and geometric period lemmas, and use a finite certificate checker. Next:
```
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
The new arithmetic evidence does not settle the uniform pointwise witness problem. A fixed finite witness set cannot solve all odd-square degrees (see #158/#163). Next mathematical target is a degree-dependent witness-selection theorem or a global norm nonsquareness argument; increasing finite coverage alone cannot remove the obstruction. No graph promotion.
