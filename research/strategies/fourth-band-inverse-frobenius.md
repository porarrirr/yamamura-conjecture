# Fourth band: nonsplit quadratic inverse Frobenius with a free linear residue

Refs #1 (target/exploration), #103 (fourth band), #179 (signed Frobenius), #202 (band bridge), #211/#229 (signed exponent classes), #240/#249 (orbit and trace boundaries). See also [Cullinan and Gajek-Leonard, INTEGERS 25 (2025), A39](https://math.colgate.edu/~integers/z39/z39.pdf) for the published Galois-to-discriminant reduction. This is a mathematical research candidate, not an integrated endpoint.

## Exact local criterion

Let p>5 be prime. Work in the band 4p^e <= n < 5p^e, e>=1, with n=s² odd. Suppose the monic form U of the cubic 3X³+4X²+6X+12 has a squarefree factorization (X-a)(X²+uX+v), where the quadratic is irreducible, v is a quadratic nonresidue, and alpha denotes its residue-class root. The roots are nonzero and not 1, since U(0)=4 and U(1)=25/3. Let A=ord(a), B=ord(alpha), and g=gcd(A,B). Write G_n=(1-X^n)/(1-X).

For n ≡ -p (mod B),
`G_n(alpha) = -alpha^(-p) * (1-alpha)^(p-1)`.
Taking the quadratic field norm gives exactly v^(-1): the norm of -1 is 1, the norm of alpha is v, and the last factor has norm 1 by Fermat. Consequently
`Res(U,G_n) = v^(-1) * (1-a^r)/(1-a)`, where r=n mod A.
In particular this resultant is a nonzero nonsquare precisely when the linear geometric quotient is a nonzero square. Unlike forcing a signed Frobenius exponent on every factor, r need not be ±1.

Here is a necessary and sufficient finite test for the existence of such an odd square residue class (independent of band membership):
1. p ≡ 7 (mod 8) and every odd prime ell dividing gcd(B,p-1) is 1 (mod 4).
2. There is an r modulo A with r ≡ -p (mod g), r square modulo A, and the linear geometric quotient a nonzero square in F_p.

Indeed v nonsquare is equivalent to alpha nonsquare: for a generator of the cyclic group F_(p²)^*, its norm generates F_p^*. Therefore B contains the full 2-part of p²-1, at least 8, and the quadratic congruence s² ≡ -p (mod B) at powers of 2 is solvable exactly when -p ≡ 1 (mod 8). Each odd prime power of B divides p-1 or p+1, since gcd(p-1,p+1)=2; -p is -1 in the former case and 1 in the latter. For r and -p agreeing modulo g, CRT first constructs their common degree residue modulo lcm(A,B). It is square modulo each full prime power in that lcm because the entire prime power comes from A or B. CRT on the square roots then supplies s. This proof does not require compatible *arbitrarily chosen* square roots on the overlap. The period can be extended by p to impose p∤s.

For the discriminant bridge, in this band p^e F_n reduces to H_4(X)^(p^e) where H_4=sum_{j=1}^4 X^j/j, because only coefficients with p-adic valuation -e survive. As G_n is monic and has constant 1, Res(G_n,H_4) has character equal to Res(U,G_n): the X-factor contributes 1, scalar powers have even exponent n-1, and swapping has even degree-product sign. Similarly n being an odd square makes the scalar/sign in disc(F_n)=(-1)^{n(n-1)/2} n Res(G_n,F_n) a square, and the scaling by p^e on n-1 terms a square. Thus the local nonsquare is a certificate for the rational discriminant. This argument also works if p divides s; the replay intentionally tests only p∤s.

## Two hard-quarter families and a limitation of pure signs

| p | a | v | A | B | accepted r | root s | e | degree n | Res(U,G_n) mod p |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1231 | 99 | 87 | 615 | 45920 | 409 | 2633 | 2 | 6932689 | 1062 |
| 5647 | 2916 | 2564 | 2823 | 10629536 | 1881 | 941097 | 3 | 885663563409 | 5071 |

Both rows satisfy 3*2^k/2 < n < 7*2^k/4 with k=floor(log_2 n), and both residues are nonsquares. At p=1231 there are 64 acceptable root residues modulo 137760, and at p=5647 there are 48 modulo 31888608. For each row fix the displayed s progression modulo p*lcm(A,B), retaining parity and p∤s. At the listed e there is an open overlap between the band and the hard dyadic quarter. Irrational rotation by log_2(p) revisits that overlap phase with a fixed margin infinitely often, even when restricting e to either parity. More explicitly, with the displayed anchor (e0,k0), take infinitely many e with (e-e0)log_2(p) arbitrarily close to an integer k-k0. After division by 2^k, the two band endpoints are then arbitrarily close to their anchor values. The overlap in n has length bounded below by a positive multiple of p^e, so the corresponding s interval has length tending to infinity. It contains a member of the fixed progression. This proves infinitely many hard-quarter square degrees for each prime, not simultaneous coverage or new finite-range records.

In both rows the nonsplit root has 8|B, and 3|A. A pure ±1 exponent cannot be negative on either factor for a square n (respectively modulo 8 and modulo 3). Making both signs positive gives character +1. The obstruction does not apply to the inverse-Frobenius exponent on the quadratic and a free r on the linear factor.

## Replay and boundary

`node Yamamura/Research/check_fourth_band_inverse_frobenius.js`
scans trial-division primes p<30000 with p=7 mod 8, enumerates the exact candidate prime-power root residues and tests every positive band exponent e<=8 for which 5p^e does not exceed 4*10^15. The replay independently builds G_n by geometric doubling in the cubic quotient and takes its direct 3x3 multiplication determinant. Hosted V8 execution of the submitted bytes: 22 primes pass the quadratic order filter, 16 also have a usable linear residue, and 215 band pairs have independent negative determinant checks. The two hard-quarter seeds are asserted separately. The finite scan is limited to this criterion, not all fourth-band witnesses.

Lean 4.36.0 now contains `Yamamura.Research.FourthBandInverseFrobenius`: kernel-reduced exact squares, hard-quarter scales, fourth-band comparisons for the two seeds, filter counts, and replay dimensions. The quadratic norm/Frobenius identity, CRT solvability criterion, root-order certificates, irrational-rotation recurrence, resultant determinant bridge, and prime-selection obstruction remain unformalized. Local verification: PASS exact Node/V8 checker (22 quadratic-filter primes, 16 linear-residue primes, 215 independent cubic determinants plus both hard-quarter seeds); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal obligation: the quadratic norm identity via Frobenius, followed by the CRT criterion, the concrete rows, and the normalized resultant bridge. Reproduce with `node Yamamura/Research/check_fourth_band_inverse_frobenius.js`, then `lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`. The pointwise obligation remains: given an arbitrary hard square degree, select an admissible prime with a nonsquare certificate, or obtain a global obstruction. Fixed-prime progressions cannot provide that alone. No Target/Result/graph/route changes.
