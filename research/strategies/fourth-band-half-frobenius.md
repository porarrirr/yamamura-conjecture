# Fourth-band half Frobenius: rational trace formula and a prime-density theorem

Refs #1 (target/exploration), #103/#176 (fourth band), #179/#214/#240 (orbit symmetries), #202 (band bridge), #259 (full inverse Frobenius, where the companion linear exponent is free). The formula below uses a different exponent, valid at different primes. This is a prose proof candidate.

## Local identity and exact square solvability

Put U=(3X³+4X²+6X+12)/3. Let p>7 be odd, with a simple F_p-root a and irreducible quadratic cofactor X²+uX+v. Let alpha be its root in F_(p²), and assume v is a nonsquare. Then v=-4/a, p∤av,. Use p≡1 mod4 below, so a is nonsquare since -4 is square. Define A=ord(a), B=ord(alpha), M=lcm(A,B), h=(p+1)/2, and C=3(1+a)(a+4)/a.

The element tau=alpha^h satisfies tau²=v, and tau^p=-tau since v is nonsquare. Therefore N(1-tau)=1-v and N(1-tau^(-1))=1-v^(-1). The linear root gives a^h=-a and a^(-h)=-a^(-1), by Euler. The denominator of the product is (1-a)(1+u+v)=U(1)=25/3. With G_n=(1-X^n)/(1-X) this proves the exact identities
```
if n ≡  h (mod M):  Res(U,G_n) = C/25,
if n ≡ -h (mod M):  Res(U,G_n) = C/100.
```
Indeed the two numerators are respectively (1+a)(1+4/a) and (1+1/a)(1+a/4). They have the same quadratic character. The excluded zeros a=-1,-4 would give 7,-140 in the integral cubic, so no such zeros occur here.

An odd square can have residue h modulo M exactly when p≡1 mod16. It can have residue -h modulo M exactly when p≡13 mod16 and every odd ell | gcd(M,p-1) is 1 mod4. To see this, v nonsquare implies alpha nonsquare via the norm of a generator, so B has the full 2-part of p²-1, at least 8; on that part the exact criterion is ±h≡1 mod8. Each odd prime power of M divides exactly one of p-1 and p+1. Its target is ±1 in the first case and zero in the second. These local tests are sufficient by CRT, including when the zero residue has odd prime-power exponent. The plus test even permits using p²-1 instead of M. The minus test sometimes needs the exact smaller period.

If n=s² is in 4p^e<=n<5p^e, n is odd, and C is nonsquare, this proves the discriminant nonsquare in Q_p. For completeness, p^e F_n reduces to H_4^(p^e), H_4=XU/4. The X-factor has resultant 1 against G_n, scalar powers and the factor p^{e(n-1)} are squares, and n and the discriminant sign are squares. Taking the odd p^e power does not change the character. This is the normalized resultant bridge of #202 (see also [Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39](https://math.colgate.edu/~integers/z39/z39.pdf) for the rational discriminant reduction).

## Exact rational prime density 1/64 for the plus criterion

This density concerns **primes**, not degrees. Let a be an algebraic root of U over Q. The cubic has no root modulo 13 and is irreducible. Let K=Q(a,zeta_16), of degree 24 by the coprime field degrees 3 and 8. In K put D=u²-4v where u=4/3+a, v=-4/a; use C as above. The three classes D,v,C are independent in K*/K*². The following degree-one reductions give exactly the three coordinate sign vectors:
 
| p | a mod p | D mod p | v mod p | C mod p | (chi(D),chi(v),chi(C)) |
|---:|---:|---:|---:|---:|:---|
| 97 | 79 | 29 | 11 | 25 | (-,+,+) |
| 113 | 59 | 28 | 21 | 16 | (+,-,+) |
| 593 | 543 | 402 | 261 | 268 | (+,+,-) |

Each listed prime is 1 mod16, the root is simple, and the radicals are units. Hensel lifting the root and a primitive 16th root gives a characteristic-zero embedding of K into Q_p, so the signs genuinely test squares in K, without a residue-field-extension ambiguity. The elementary multiquadratic extension K(sqrt(D),sqrt(v),sqrt(C))/K consequently has degree eight. By the [Chebotarev density theorem for prime ideals](https://www.jmilne.org/math/CourseNotes/ANT210.pdf#page=129), one eighth of K-prime ideals have all three signs negative; as usual the theorem gives the prime counting asymptotic with main term Li(x)/8. Prime ideals of absolute residue degree >1 contribute O(sqrt(x)) and can be discarded. A degree-one prime ideal with all signs negative lies over p≡1 mod16 by its 16th root of unity, and D nonsquare makes its cubic root the unique F_p-root. Conversely, each such favorable rational prime contributes exactly eight degree-one ideals of the specified sign (one cubic root, eight roots of unity). The finite bad set has no effect. This gives Li(x)/64 rational primes for the favorable plus case. No GRH.

Every prime counted here gives infinitely many degrees in the difficult dyadic quarter. Fix one odd square-root residue s modulo M (and, if desired, modulo pM with p∤s). For each large e whose fourth band has an overlap with a hard quarter of length at least c p^e, the overlap in s has length tending to infinity, so contains this progression. Such e are infinite: the hard-quarter interval after division by 2^k is [3/2,7/4), and density of e log_2(p) modulo 1 ensures infinitely many e with 4p^e/2^k in (3/2,13/8), a range where the overlap has a fixed positive margin. This argument works with e of either specified parity. It does not give a favorable prime for a prescribed degree.

## Replay

At p=733 the minus case gives n=1659503169=40737², e=3, with resultant 33; M=179096 suffices but p²-1 does not. At p=3217 the plus case gives n=437318979581929=20912173², e=4, with resultant 2611. Both are in the hard dyadic quarter and neither p satisfies the #259 inverse-Frobenius requirement p≡7 mod8.

`node Yamamura/Research/check_fourth_band_half_frobenius.js` scans all trial-division primes p<14000 with p=1 or 13 mod16. Among roots with the three negative signs, 24 primes meet the exact root-solvability test, and 26 fail it (all in the minus case). For accepted primes it checks all eligible e<=9 with 5p^e<=4*10^15 and p∤s, using the direct 3x3 cubic quotient determinant, obtaining 185 matches. Lean 4.36.0 now contains `Yamamura.Research.FourthBandHalfFrobenius`: kernel-reduced exact density arithmetic, hard-quarter/fourth-band scale data for the explicit seeds at 733 and 3217, nonsquare Euler certificates of their resultant residues, inverse-Frobenius exclusion residues, and replay dimensions. The trace-zero norm identities are kernel-checked in `Yamamura.Research.TraceZeroNorm`; the exact CRT lemma, Kummer independence/Chebotarev density proof, cubic determinant certification, and #202 bridge remain unformalized. Local verification: PASS exact V8 replay (three independent rank reductions, 185 quotient determinants, 24 eligible primes and 26 failed square-CRT controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: trace-zero norm identities and the exact CRT lemma; density then needs the separate Chebotarev dependency. Mathematical gap: prime density only constructs infinite families, and does not select a prime for each prescribed hard-quarter degree. No final proof claimed.
