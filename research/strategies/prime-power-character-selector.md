# Exact factorization-free moving-prime selector for nonsingular bands

Refs #1 (exploration), #49/#202 (band formula), #392 (square normalization including ramification), #422 (a different Jacobi test on actual gcd-free norm factors), #445 (highest-band obstruction). This is a pointwise witness test plus a finite hard block, not an existence theorem for every degree.

Let odd n=s², fix a band m≥2 and exponent e≥1, and choose any prime window (L,U] lying in
```
max(2,m,floor((n/(m+1))^(1/e))) ≤ L < U ≤ floor((n/m)^(1/e)).
```
For any odd prime p in the window the leading digit is m with p>m. The algorithm below determines the exact product of all nonsingular unit witnesses in the window, including p|s when present. It does not factor an actual norm or even need a list of primes in the selected window. It can recover an individual prime by bisection if the product is nontrivial.

## 1. One small seed over a composite modulus

Put H_m=Σ_(j=1)^m X^j/j and K_m=mH_m/X, monic of degree m−1. In any ring Z/D with primes dividing D>m, form
```
S = Res(K_m,G_n) mod D,       G_n=(X^n−1)/(X−1).
```
The actual leading reduction of p^e F_n is H_m^(p^e) for each p|D. Multiplicativity of the resultant and Frobenius on F_p give Res(G_n,p^e F_n)≡Res(G_n,H_m) mod p even when G_n is inseparable. The factor X in H_m has resultant one, the factor 1/m occurs to the even power n−1, and reversing the resultant causes no sign. The initial discriminant factor n is a rational square, regardless of its reduction at p. Thus:
* p|S exactly when the normalized leading resultant vanishes (leave its local class undecided here);
* S a nonzero square mod p means the actual discriminant is a local square;
* S a nonsquare mod p gives an actual local nonsquare witness.

Compute G_n mod K_m by binary doubling, using G_(2k)=G_k(1+X^k), G_(2k+1)=G_(2k)+X^(2k). This avoids dividing by X−1 or needing it to be invertible. The seed is a multiplication determinant in degree m−1; an integer lift of the matrix followed by Bareiss and reduction avoids division by nonunits in Z/D. For m=2 the seed reduces to (2^n+1)/3; compute 2^n modulo 3D before the exact division, which also works when 3|D.

## 2. Exact AP prime products with no prime factorization

Fix an even power of two M. Residues below are in (Z/M)^×. Define F_a(x) as the product of all positive integers ≤x in residue a, L_a(x) as the product of p over all prime powers p^k≤x with p^k≡a mod M, and P_a(x) as the product of primes p≤x in residue a. Two product inversions yield
```
L_a(x) = ∏_(r≤x, gcd(r,M)=1) F_(a r⁻¹)(floor(x/r))^μ(r),
P_a(x) = ∏_(j≥1) ∏_(b^j=a mod M) L_b(floor(x^(1/j)))^μ(j).
```
In the first, expand each integer in F_a as the product of p over prime powers dividing that integer. It yields F_a(x)=∏_r L_(a r⁻¹)(floor(x/r)); the first inversion follows by combining the r,s indices and summing μ over their divisors. In the second, the total exponent of a fixed p at each k with p^k≤x and p^k≡a is Σ_(j|k)μ(j), so only k=1 survives. No assumption that raising residues to j is bijective is needed. Compute the μ table by divisor-sum subtraction starting with μ(1)=1. Group positive/negative factors into two integers before taking the exact quotient.

## 3. A full set of negative primes, not only its parity

For t≥1 set a_t=1+2^t and M_t=2^(t+1), and D_t=P_(a_t)(U)/P_(a_t)(L). This is exactly the squarefree product of p in the window for which v₂(p−1)=t. Put B=the odd part of lcm(1,…,U). Compute S_t over D_t using §1. Then the complete nonsingular witness product in this group is
```
W_t = gcd(D_t, S_t^(2^(t−1) B)+1).
```
Indeed p−1=2^t u with odd u|B. The exponent is (p−1)/2 times the odd integer B/u, so the power is Euler's quadratic character at nonsingular p. A singular p divides S_t and is automatically not included; gcd(D_t,S_t) reports the singular product separately. Thus W_t=1 is an exact negative result for **unit witnesses in this window**, not merely an even-count Jacobi result. This uses at most floor(log₂ U) group powers, not counting the integer work for AP products. No sublinear running-time claim is made.

If W_t>1, split the interval at k and test gcd(W_t,P_(a_t)(k)/P_(a_t)(L))>1, recursing into the occupied half. A singleton yields a prime in W_t without factoring W_t. Summing over groups or exponents does not impose any parity-cancellation assumption; the selector may be applied to different windows for different n.

## 4. Finite checks and the remaining mathematical gap

Hosted V8: 446 AP product comparisons against an independent sieve; 117 per-prime comparisons against independent Euclidean resultants of the actual mod-p coefficient polynomial, including four singular controls; an additional ramified actual check s=35,p=7,m=3,e=3. A fresh batch computes exact certificates for all 64 consecutive odd roots 58,117,983 through 58,118,109 in the third dyadic quarter, at band 2 and varying primes in the same exponent-five scale. No priority claim about these degrees. For the first root, the t=1 batch contains four negative primes (1031,1039,1091,1103). Its ordinary product-of-signs check is positive; the powering/gcd extracts all four. This strictly improves only the aggregate parity test, not an explicit per-prime character loop.

Replay `node Yamamura/Research/check_prime_power_character_selector.js`; the JSON reports all 64 selected primes and verification counters. Lean 4.36.0 now contains `Yamamura.Research.PrimePowerCharacterSelector`: kernel-reduced exact first hard-root square, dyadic-quarter and exponent-five scale bounds, modular seed congruence, Euler nonresidue certificate, four-prime negative-batch arithmetic, even-parity control, and ramified control parameters. The finite AP-product inversions, Bareiss determinant certificate, Euler-character group gcd theorem, whole 64-degree batch, and existing actual band bridge remain unformalized. Local verification: PASS hosted V8 replay (446 AP comparisons, 117 per-prime comparisons, 4 singular controls, 64 selected primes); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: finite AP-product inversions and the Euler-character group gcd theorem, then link the existing actual band bridge. What remains is an argument forcing W_t>1 for **every** prescribed remaining degree in an allowed window, or a different proof for degrees where every useful window has W_t=1. The finite block and algebraic selector do not supply this positivity.

## Lean verification status

`Yamamura.Research.PrimePowerCharacterSelector` now compiles under Lean 4.36 and is kernel-checked: exact degree/window/seed-congruence controls for the first hard root, Euler nonresidue certificate of the seed residue, and the four-prime negative batch data with even aggregate parity. Registered as graph node `prime-power-character-selector-input`. AP product inversion, grouped Euler gcd, and the actual band bridge remain unformalized.
