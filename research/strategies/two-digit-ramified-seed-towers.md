# Two-digit ramified norm formula, including a singular identity fiber

Refs #1 (target/exploration), #122/#137 (local depth, nonsplit computation), #291/#293/#309/#313 (ramified inflation), #329 (verified split example). The present direct argument only covers shallow seeds, but works at once without split roots, even with a singular identity fiber or a multiplier larger than p.

Let p be odd, m odd, p∤m, h=floor(log_p m), r>=2, P=p^r, and n=mP. Define the seed J(X)=p^h sum_{j=1}^m X^j/j. Assume v_p J(w) is either 0 or 1 at every m-th root of unity w (computed in the unramified splitting field). Let t be the number of valuation-one roots, v=v_p J(1), D the residue of the product of all J(w) divided by p^t, and u=J(1)/p^v mod p. Then the exact actual discriminant data are
```
valuation = P*t - v - r*(n-2) - h*(n-1);
normalized residue = (-1)^(n(n-1)/2) * m * D / u.
```
In particular when m is square and r even, p certifies discriminant nonsquareness iff t-v is odd or mD/u is a nonsquare. A singular identity orbit counts one less than other orbits, because G_n omits the critical root 1.

## Two-digit proof

Each n-th root is eta*xi with eta^m=xi^P=1. In p^(r+h)F_n(eta*xi) the terms with k multiple of P produce exactly J(eta^P), independent of xi. If h>=1 the other terms have valuation at least h+1>=2, and the constant term has valuation at least 2. If h=0 only indices k=p^(r-1)(ip+j), 0<=i<m, 1<=j<p, can contribute at valuation one. Dividing this layer by p and reducing in the residue field kills the wild factor, since every p-power root reduces to 1. The remaining sum factors as
```
(sum_{i=0}^{m-1} eta^(P*i)) * (sum_{j=1}^{p-1} eta^(p^(r-1)*j)/j).
```
For eta!=1 the first factor vanishes; for eta=1 the second factor vanishes by pairing j with p-j. Thus the difference from J(eta^P) has valuation strictly >1, sufficient for its valuation and normalized residue to agree with the seed. Raising eta to P permutes the tame roots, which is enough even when not all tame roots are rational over Q_p. The full root product has valuation P*t and residue D^P=D, since the tame product is a rational unit. Removing 1 divides by one identity value. Finally disc(F_n)=(-1)^(n(n-1)/2) n Res(G_n,F_n); extracting the normalization p^(r+h) on n-1 factors gives exactly the formula.

To calculate without factoring X^m-1, take the multiplication matrix of J in Z/p²[X]/(X^m-1), eliminate unit pivots and divide the remaining block by p. Its dimension t equals the mod-p gcd degree and invertibility of the divided block is equivalent to shallowness on all Frobenius orbits: after unramified splitting the multiplication map is diagonal in the evaluation basis, so its Smith exponents are the valuations of the values. The signed pivot product, with the p's removed, is D.

## Exact non-completely-split and identity controls

| p | m | h | zero a mod p | t | v | D | unit for even r | conclusion at p |
|---:|---:|---:|---:|---:|---:|---:|---:|:---|
| 37 | 9 | 0 | 26 | 1 | 0 | 4 | 25 | locally nonsquare for even r; #329 control |
| 313 | 169 | 0 | 48 | 1 | 0 | 244 | 183 | locally nonsquare for every r>=2 |
| 757 | 49 | 0 | 62 | 1 | 0 | 419 | 128 | locally nonsquare for every r>=2 |
| 11 | 25 | 1 | 9 | 1 | 0 | 5 | 10 | locally nonsquare for even r |
| 109 | 25 | 0 | 1 | 1 | 1 | 58 | 106 | locally square for every even r |
| 3 | 169 | 4 | 1 | 1 | 1 | 2 | 1 | locally square for every even r |

For the 313 and 757 rows not all tame roots split over F_p: 169∤312 and 49∤756. The unique singular root itself is split. Both p are 1 mod4, and their indicated units are nonsquares, so the odd-r case follows from the unit even when the valuation is even. For p=757, m=49, r=2 the degree is 28,079,401, already in the third dyadic quarter. For the obstructing p=109 identity row, r=4 gives degree 3,528,954,025 in the same quarter, and J(1)=10682 mod 109² has valuation one. Both families meet the difficult quarter infinitely often by irrational rotation of 2 log_2(p). The obstruction is only to using this p, not to the conjecture.

Replay `node Yamamura/Research/check_two_digit_ramified_seed_towers.js`: exact hosted V8 passed 1,092 checked pairs (odd square m<=169, odd prime p<=1100, p∤m). There are 14 singular pairs; one is rejected for greater depth (m=121,p=5); six selected shallow pairs are checked independently by Hensel-lifting their unique split zero and computing the resultant against the deflated polynomial modulo p. Lean 4.36.0 now contains `Yamamura.Research.TwoDigitRamifiedSeedTowers`: kernel-reduced exact unit Euler certificates, shallow valuation-layer parities, stem-Hensel root congruences, independent shallow value layers, and scan dimensions. The denominator-layer finite-sum factorization, multiplication-matrix Smith normalization, resultant formula, and full two-digit root-product assembly remain unformalized. Local verification: PASS exact hosted V8 replay (1,092 checked pairs, 14 singular pairs, six independent Hensel/resultant controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: write the denominator-layer factorization as a finite sum and assemble the two-digit root product. Next `lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`. The pointwise problem is still to find a usable witness for each prescribed hard square, not simply for these towers. No Target/Result/graph/route/verifier edits.

## Lean denominator layer input

`Yamamura.Research.DenominatorLayerInput` kernel-checks the first formal goal inputs: the geometric denominator-layer cancellation `(x−1)·∑x^i = x^n − 1`, telescoping ratio products `∏ f(i+1)/f(i) = f(n)/f(0)` (the two-digit root product input), and nonzero denominator extraction when `x^n ≠ 1`. Registered as graph node `denominator-layer-input`. The explicit layer cancellation assembly for singular identity fibres and the full two-digit root product criterion remain unformalized.
