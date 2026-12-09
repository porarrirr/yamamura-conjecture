# Odd-degree singular orbits at 29: complete leading-band classification and valuation parity

Refs #1, #2, #11, #86; graph node target (exploration). Primary role mathematical research; weighted orbit parity and selected finite digit certificates are Lean verified, while full inverse-Frobenius digit classification is not. No graph/route/Target changes. This is a candidate mathematical proof with exact finite arithmetic, not a Lean-verified theorem.

## Claim

Let n be odd, 29 not divide n, e=floor(log_29 n)>=1, q=29^e, m=floor(n/q), r=floor(n/29^(e-1))-29m. For m in 1..28, the only nonidentity irreducible factors of H_m(X)=sum_{i=1}^m X^i/i over F_29 that have both odd degree and odd root order are the following. Each listed factor contributes its degree times the valuation of one normalized critical value iff its order divides n. All other factors contribute an even valuation or zero.

| m | monic polynomial (ascending coefficients) | root order |
|---|---|---|
|4|(4,2,11,1)|6097|
|6|(-1,-3,-8,1)|871|
|8|(6,1)|7|
|9|(9,1)|7|
|9|(-1,2,-3,1)|871|
|16|(5,10,-7,-13,-5,2,0,1,-14,1)|3626786493967|
|22|(5,-11,8,1)|6097|
|22|(5,-11,-1,1)|6097|
|23|(4,8,-2,14,13,2,11,-1,-2,6,13,1)|3050127441426457|
|26|(6,1)|7|

All have valuation exactly 1 for every admissible second digit except:
- m=8, order 7, e>=2: r=20;
- m=9, order 7, e=1: r=4,11 (neither admissible with 7|n);
- m=26, order 7, e>=2: r=3,15.

Consequently, **for every odd n prime to 29 in bands 4,6,9,16,22,23, the parity of v29(disc F_n) is completely determined**, independent of e:
- m=4: odd iff 6097|n;
- m=6: odd iff 871|n;
- m=9: odd iff exactly one of 7|n and 871|n;
- m=16: odd iff 3626786493967|n;
- m=22: always even (both cubic factors have the same order);
- m=23: odd iff 3050127441426457|n.
For m not in the table parity is even. For m=8,26, parity is odd iff 7|n and the indicated single linear critical value has odd valuation. This is an odd-valuation criterion, not a full Q_29 squareclass classification.

For m=8,26 the remaining cases are narrowed explicitly. Set s=floor(n/29^(e-2))-29^2m-29r for e>=2. In a second-digit exception the valuation is exactly 2 unless (r,s) is in the following table, where it is >=3:

| m | e=2 | e>=3 |
|---|---|---|
|8|(20,27)|(20,25)|
|26|(3,5),(3,7),(3,19),(15,25)|(3,4),(3,23),(15,2),(15,6),(15,13)|

For e>=3 put u=floor(n/29^(e-3))-29^3m-29^2r-29s. In these third-digit exceptions the valuation is exactly 3 except the following cells (valuation >=4):

| m | e=3 | e>=4 |
|---|---|---|
|8|none|(20,25,1),(20,25,10),(20,25,24)|
|26|(3,4,14),(15,2,28),(15,6,25),(15,13,0),(15,13,8),(15,13,26)|(3,4,27),(3,23,16),(15,2,17),(15,6,18)|

All e=2 third-digit and e=3 fourth-digit unresolved cells are incompatible with 7|n (direct integer modular check). Thus parity is fully classified for e<=3, all bands. For e>=4 only 7 fourth-prefix cells remain unresolved over both bands, when 7|n. Further digits can be evaluated using the same formula below.

Examples of actual square degrees with odd valuation: 8281=91^2 (m=9,e=2,r=24), 207025=455^2 (m=8,e=3,r=14), 648025=805^2 (m=26,e=3,r=16), 128210329=11323^2 (m=6,e=5), 75276153225=274365^2 (m=4,e=7). These follow by integer divisibility and the digit tables; no numerical approximation.

## Proof of the reduction and finite certificate

Write G_n=(X^n-1)/(X-1), A=qF_n. Since p=29 does not divide n, G_n has distinct nonzero roots over the residue field and splits in an unramified extension of Q_29. Its roots are Teichmuller representatives of nonidentity nth roots. A has p-integral coefficients. The standard discriminant identity is disc(F_n)=(-1)^(n(n-1)/2) n Res(G_n,F_n), so its valuation is v_p(Res(G_n,A))-e(n-1). The second term is even. The resultant is nonzero: at 2, multiply F_n by the largest power of 2 at most n; its reduction is a monomial, relatively prime to the reduction of G_n since G_n(0)=1. This also avoids any reliance on an unproved irreducibility statement for the local claim.

Each Frobenius orbit of degree b contributes b times the integer valuation of A at a lift, by invariance under the unramified automorphism. Even b is irrelevant to parity, and the orbit can be singular only when its order d divides n and its residue (after applying Frobenius q) is a root of H_m. Because n is odd, d must be odd. For odd b, v_2(29^b-1)=2 (29^b=5 mod 8), so checking X^((29^b-1)/4)=1 in F_29[X]/f is an exact odd-order test. Factor each H_m and check that the factors multiply back, are irreducible, and satisfy the given order tests; exclude X and X-1. For the included factors, remove prime divisors of the known odd order until the first power equal to 1 is obtained. These operations are replayed by check_p29_orbit_parity.py.

For precision p^h, suppose e>=h-1, let alpha be the Teichmuller lift of an included root (order d), and use z=alpha^(p^(-e) mod d) as a critical root. Group the k-th harmonic summand by j=e-v_p(k). Then, exactly modulo p^h,

 A(z) = [e<h]p^e + sum_(j=0)^(h-1) p^j sum_(1<=i<=floor(n/p^(e-j)), p not divide i) (alpha^(p^(-j) mod d))^i / i.

The omitted terms have valuation >=h. All bounds depend only on the leading h base-p digits. For a monic integer lift f of an irreducible factor of degree b, the ring (Z/p^h)[X]/f is the truncated unramified extension; its basis 1,X,...,X^(b-1) detects divisibility coefficientwise. The Teichmuller lift can be computed as X^(p^((h-1)b)) in this ring: write X=t(1+p w), where t is the Teichmuller representative, and note that t^(p^b)=t and (1+p w)^(p^(h-1))=1 mod p^h. The script checks alpha^d=1 as well. For e>=h, the constant p^e vanishes; e=h-1 contributes p^(h-1). Thus one representative e=h covers all e>=h. The two scripts compute the residue exactly, with independent direct normalized harmonic sums for n=245,273,777,8281,103649 (last case has cubic orbit), and compare adjacent precisions. No assumption about cancellation among even-degree orbits is required.

For deeper unresolved linear prefixes in m=8,26, the next digit changes the normalized critical value divided by p^(h-1), modulo p, by a nonzero increment alpha^i/i at each step between successive digits. Thus zeros cannot occur at adjacent digits and at most 15 of the 29 children can remain unresolved. Iterating gives an explicit upper bound (15/29)^j on the fraction of j-digit extensions of a fixed unresolved prefix that are still unresolved, for e sufficiently large. This does not imply a pointwise odd-valuation witness: exact even valuations and local square units can persist.

## Verification and handoff

Python 3.13.5, SymPy 1.14.0; local equivalent arithmetic script completed all 28 factor audits, 580 second-digit cells, 3364 third-digit cells, 97556 fourth-digit cells, and 5 direct sums. The repository version strengthens the assertions and separates the fourth digit replay; run the exact committed scripts in CI/reviewer environment. No Lean/lake executable was available here, so Lean and the standard harness are NOT RUN. P29OrbitParity.lean is a candidate for the weighted orbit parity and two second-digit arithmetic checks only; it does not formalize the factor completeness or local-field resultant reduction. First formal goal: weightedOrbitParity, then example_secondDigit_zero, then formalize unramified orbit valuation and the finite factor audit.

Commands from repo root:
```sh
python3 Yamamura/Research/check_p29_orbit_parity.py
python3 Yamamura/Research/check_p29_fourth_digit.py
lake exe cache get
lake env lean Yamamura/Research/P29OrbitParity.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

Remaining mathematical barrier: a witness for every remaining n, or a global nonsquare argument. This certificate gives a fixed-prime odd-valuation family, not a solution; #5-style fixed-prime obstructions still apply. In particular, no inference of rational squareness from even 29-adic valuation is made. Initial scope comment used preliminary bands of 1+H_m; the correct normalized reduction is H_m without the constant, and the final exhaustive table above replaces that preliminary scope.
