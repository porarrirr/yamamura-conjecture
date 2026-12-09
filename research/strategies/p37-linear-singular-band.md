# Exact linear singular-orbit valuations at p=37

Role: mathematical research, root issue #1 / node target / exploration. Candidate, not formal. Related #97 (p=23), #107 (p=31), #151 (normalized resultant), #12 (unramified roots). Main status remains exploratory. No changes to Target, graph or active route.

## Claim

Let p=37, n odd, 9|n, p∤n, e=floor(log_p n), and write n's leading base-p digits as (m,b,c,...). For m in {9,10,13,17,19}, the following give sufficient conditions for an odd discriminant valuation (and hence nonsquareness):
- m=9, e≥2, b≠10;
- m=10, e≥2, b≠2;
- m=17, e≥2, b∉{4,24};
- m=19, e≥2, b≠27;
- m=13, e≥3, either b=6 or b=8 and c≠26.

The four single-root cases have v_p(D_n)=1-e(n-1). The paired case has v_p(D_n)=3-e(n-1). A deeper finite tree below gives exact valuations in all digit cells at sufficient precision, except two surviving prefixes in band 17. No inference of global squareness from even local valuation.

For squares n=s² with odd 3|s and 37∤s, every listed sufficient condition admits arbitrarily large examples, including infinitely many in the unresolved dyadic quarter.

## Proof

Write G_n=(X^n-1)/(X-1), A=p^e F_n. The derivative is G_n, and hence D_n=(-1)^(n(n-1)/2) n p^(-e(n-1)) Res(G_n,A). Since p∤n, G_n has distinct roots in the unramified splitting extension of Q_p; reduction gives a bijection on its roots, namely the nonidentity nth roots of unity. The valuations of A at these roots are nonnegative integers. Mod p, A=X^(p^e) H_m(X^(p^e)), where H_m(X)=sum_{j=1}^m X^(j-1)/j. Frobenius preserves the zero locus of H_m (its coefficients lie in F_p). Thus all possible singular roots are the odd-order nonidentity zeros of H_m, since n is odd.

Exact finite-field certificates in the companion script verify the complete factorization of H_m for the five m: each displayed factor is checked for irreducibility using X^(p^d)=X mod f and gcd(X^(p^(d/q))-X,f)=1 for every prime q|d, plus the product identity. A root of an irreducible degree-d factor has odd order iff X^oddpart(p^d-1)=1 modulo that factor. The complete nonidentity odd-order list is:
m=9: 26 (order 3);
m=10: 16 (order 9);
m=13: 33,34 (both order 9);
m=17: 34 (order 9);
m=19: 33 (order 9).
The possible identity root (in bands 17,19) is not a root of G_n since p∤n. The repeated factor in band 9 still contributes only one root of G_n. The order-3 root is present under 3|n; the order-9 roots require 9|n, as in the claim. All square examples automatically satisfy 9|n. Band 9 alone also works under 3|n.

Let z_r be the Teichmuller root lifting r, so z_r^p=z_r and z_r^(p-1)=1. At precision p^t, z_r=r^(p^(t-1)) mod p^t by Euler's theorem and uniqueness of the lift. Let k≤e, N_l=floor(n/p^(e-l)) for 0≤l<k, i.e. the prefix of length l+1. Grouping coefficients by exact p-adic valuation gives
A(z_r) ≡ sum_{l=0}^{k-1} p^l sum_{1≤j≤N_l, p∤j} z_r^j/j (mod p^k).
Indeed terms with index p^(e-l)j have that value by z_r^p=z_r; all omitted terms and the constant are divisible by p^k. This requires k≤e, not k≤e+1.

For precision p^t the inner sum can reduce its upper limit modulo p^t(p-1): its summands are periodic with that period, and one full period is zero modulo p^t. CRT gives the product of the sum of inverse units mod p^t and the geometric sum of z_r^a over a mod p-1; the latter is zero since z_r−1 is a unit and z_r^(p-1)=1. This avoids huge harmonic sums even when n is enormous.

## Exact zero-prefix tree

A prefix of length k is zero if the displayed residue is zero modulo p^k. A zero prefix has only the listed zero children; every other child has valuation exactly k. At a nonzero prefix no deeper computation is necessary. Start with (m), always zero for the indicated root.

| m,r | zero prefix | zero next digits |
|---|---|---|
|9,26|9|10|
|9,26|9,10|5,17,23,34|
|9,26|9,10,23|10|
|9,26|9,10,23,10|0,9|
|9,26|9,10,23,10,0|22,30|
|10,16|10|2|
|10,16|10,2|3|
|10,16|10,2,3|27|
|10,16|10,2,3,27|31|
|13,33|13|6|
|13,34|13|8|
|13,34|13,8|26|
|17,34|17|4,24|
|17,34|17,4|3|
|17,34|17,24|2|
|17,34|17,4,3|32|
|17,34|17,24,2|10,14|
|17,34|17,4,3,32|0,13,17|
|17,34|17,24,2,10|33|
|17,34|17,24,2,14|26|
|17,34|17,4,3,32,0|28|
|17,34|17,24,2,14,26|9|
|17,34|17,4,3,32,0,28|22|
|17,34|17,24,2,14,26,9|31|
|19,33|19|27|

Any reachable zero prefix of length less than seven not listed has no zero children. The tree terminates by depth seven for band 9, six for band 10, four for band 13, and three for band 19. It has two surviving depth-seven prefixes in band 17: (17,4,3,32,0,28,22) and (17,24,2,14,26,9,31). The remaining valuations there are ≥7 and not classified. For e less than the depth at which a valuation is certified, do not apply that cell: the constant term can intervene.

In band 13, b=6 gives (v_33,v_34)=(2,1) at e≥3; b=8,c≠26 gives (1,2) at e≥3; b=8,c=26 gives (1,3) at e≥4. All other b give (1,1). Thus the first two cells have odd valuation, whereas the latter cells may still have a nonsquare unit. In each single-root band, any first nonzero prefix at depth k≤e determines v_p(D_n)=k-1-e(n-1) when the corresponding root is present. Since n is odd, parity is just the root valuation parity.

## Infinite hard-quarter families

Fix any sufficient two- or three-digit prefix, with interval [a p^e,b p^e), 1≤a<b≤p. The interval of square roots grows unboundedly in length. Hence for all sufficiently large e one can take an odd multiple of 3 not divisible by 37 in that interval. For hard-quarter examples, take a smaller nonempty interval [a',b') inside [a,b) with b'/a'<7/6. The irrationality of log_2(37) follows from unique factorization. Density of irrational rotations gives infinitely many e with the entire smaller interval [a'p^e,b'p^e) inside [3*2^(E-1),7*2^(E-2)) for some integer E. Its square-root interval grows as before. This proves existence of arbitrarily large hard-quarter witnesses, not coverage of all such degrees.

Exact examples in the hard quarter, with root valuations:
- 854391494889 (band 9): [1]
- 949320897561 (band 10): [1]
- 912825369 (band 13): [2,1]
- 59712200752689 (band 17): [1]
- 1803716150625 (band 19): [1]

## Verification and next obligation

Python 3.13.5, SymPy 1.14.0. Local equivalent exact replay: 21 irreducible factor certificates, 1406 tree cells, seven independent direct coefficient evaluations, five hard-quarter square certificates. 6.14 seconds, peak 225088 KiB. The committed script is a transcription of that run; fresh checkout replay not run. Command:
    python3 Yamamura/Research/check_p37_linear_singular.py

Lean/lake/elan absent; cache, project tests and verifier NOT RUN. First unresolved formal goal: for p=37 and 1<r<37 lifting a nonidentity root, prove the coefficient-layer congruence for e≥k and periodic harmonic sum reduction; then verify the finite factor certificates and digit tree, and connect to the unramified resultant valuation bridge. Next commands:
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No graph promotion or active route change. The two deeper band-17 cells, local units at even valuation, and pointwise degree-adaptive witness selection remain unresolved. This is not a proof or refutation of Yamamura's conjecture.
