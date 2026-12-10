# A signed test for external conductor cancellation

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7575061558)), #504, #519, #520. Exploration only. This is a sufficient test for nonsquareness across the **full** product when supplied its actual cross-gcd, not a proof that the test always succeeds or already evaluates that full gcd.

## Setup and two external symbols

Let Y=a+bη+cη² be the isolated conductor-189 norm from #504, scaled only by primes at most n. Let P=N(Y) and let X be the product of **every other** conductor factor. For odd square n the discriminant differs from PX by a rational square, up to a possible scalar supported at p≤n (which is irrelevant to this above-degree test). One may remove **all** integer content g=gcd(a,b,c), not just its small-prime part: replace Y by Y/g and X by X·g³. Then PX is unchanged and so is the high signed Hilbert product; at a split prime the β labels have product 1 so common valuation layers cancel in the sign, and at all other primes the rational scalar has trivial marked sign as in #504. Use the normalized coordinates and complement below. Write
```
A=(a+21c)^2−b(21b+28c),  B=28c^2−ab,  C=b^2−c(a+21c).
```
These are the coordinates of adj(Y), as multiplication by Y on the cubic algebra. The coordinates are now primitive; write h=gcd(B,C). Set H to the part of h supported on primes p>n, with all primes dividing c removed. Then precisely the primes in H have two zero labels. For h=0 the element must be constant; after transfer there is no nontrivial high residual.

Let G be gcd(P,X) stripped of all p≤n. Split it as G₁ G₂, where G₁ uses exactly primes of H, retaining **their exponents in G**, and G₂ the remainder. These prime-support operations need only repeated gcd and exact division. Let U=B/h and V=C/h. Remove from G₁ all prime powers at primes dividing V(U+3V), to obtain G₁′. Define
```
J_int = Jacobi(−2c(b+3c), H),
J_ext = Jacobi(−2V(U+3V), G₁′) · Jacobi(−2C(B+3C), G₂).
```
Empty moduli give +1. Let S be the true above-degree signed Hilbert product for Y and β from #504, including the lower-prime subtraction. Then
**if S differs from J_int·J_ext, PX has odd valuation at at least one p>n**. In particular a negative residual S and product +1 prove the sought global nonsquareness for the given n. Equality is inconclusive. This test does not need to factor G or H and can succeed even when both are nontrivial.

## Derivation

After #520 subtracts the common valuation layers of the two vanishing labels at each rank-one prime, the parity of P is carried by a single excess-depth label if it is odd. The resulting marked sign is S/J_int. For one vanishing label, adj(Y) reduces to rank one: its surviving label is exactly the zero label of Y; the coordinate ratio B/C identifies it. The Jacobi numerator in G₂ is therefore the β squareclass at that label, up to a square. It is a unit at all primes of G₂: c need not be a unit there, but C is because adj(Y) has rank one, and B/C cannot equal −3 (the cubic at −3 equals 8).

For two zero labels at x,y, put r=b/c, q=a/c−r²+21, δ=f(r), f(T)=T³−21T−28. By #520,
`Y(x)/c=q−δ/(x−r)` and likewise for y. Let k be the minimum of their depths. If one depth is strictly larger, cancellation modulo p after division by p^k requires q/p^k unit and the unique deeper label satisfies
```
x = r + (δ/p^k)/(q/p^k) = U/V         (mod p).
```
The last equality follows from q=−C/c², δ=(−B+rC)/c² and v_p(h)=k. It also proves that V and U+3V are units whenever there is a deeper label. Thus if the parity of P is odd, its unique excess-depth mark is recovered from U/V and that prime is retained in G₁′. If both depths are equal, P is even; under a hypothetical even valuation of PX, the exponent in G₁ is then even. At such a prime an arbitrary nonzero sign, or omitting the prime, has no effect.

Suppose PX has even valuation at all p>n. Then v_p(P) and v_p(X) have the same parity, so min(v_p(P),v_p(X)) is odd exactly where both are odd. This minimum is the exponent in G. The above two labels and their Jacobi numerators therefore encode the sign S/J_int precisely through J_ext. Primes split in E but not B have even Y depths and contribute +1; good inert E primes dividing P would force rough content, already excluded. This proves the sufficient test. No assumption is made about G being empty or about every p∣G producing an odd valuation.

## Checks, scope and next target

`node Yamamura/Research/check_189_signed_cross_filter.js` runs 120 independent exact CRT controls across four primes split in the B field of #504. These are **synthetic cubic elements and complementary products**, not claims of new harmonic witnesses. They cover 49 square-parity controls with no false obstruction (40 deliberately constructed), 11 detected mismatches, and 265 odd-minimum cross-label sign checks. Nontrivial common content is inserted and independently transferred from the cubic into the external product. The roots are Hensel-lifted to p^7, third-coefficient interpolation checks all input depths, and modular quotient formulas are independently contrasted with labels and true norm valuations. The code excludes untested primes by a fixed pool only for this experiment.

First remaining real test: compute G for all complement conductors at n=26,040,609, or obtain an actual prime from the isolated R189 and check it directly across all conductors. A low-conductor prefix only tests a partial product. This filter does not establish pointwise existence for all n. The Lean candidate in `Yamamura.Research.Conductor189SignedCross` now compiles with Lean 4.36.0 with no `sorry`: kernel-checked minimum-parity arithmetic, excess-label polynomial identity, and exact replay dimensions. Adjugate ratio decomposition, Jacobi symbol bridge, deflated-ratio propagation, and the full signed cross-gcd computation remain unformalized. PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.Conductor189SignedCross` and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.Conductor189SignedCross` compiles under Lean 4.36 and is kernel-checked: minimum valuation parity transfer `min m n % 2 = n % 2` under equal parity, the excess-label polynomial identity at the adjugate ratio, replay dimension arithmetic, and CRT control certificates. Registered as graph node `conductor-189-signed-cross-input`. The two-Jacobi signed residual comparison, rough cross-gcd computation, and forced-prime identification remain unformalized.
