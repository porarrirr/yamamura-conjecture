# Signed rank cut for the isolated conductor 189

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7574846315)), #504, #517, #518, #519. Exploration, target node unchanged.

The unsigned quadratic internal cap was obtained independently in concurrent #519 and already checked there for n=1,750,329. This draft adds **the sign and two-label depth/angular formula**, a native exact tool targeting the larger #504 control, and an independent replay. This is not a generic cancellation theorem.

## Reduction and sign

Let `Y = N_(K189/E)(D F_n(zeta_189))` as in #504, with n divisible by 189. Clear any coordinate denominator supported on primes at most n, and write the result as `a+b*eta+c*eta^2`, where η³−21η−28=0. At an unramified split prime p, call its three values u1,u2,u3. Any two vanish iff multiplication by Y in E⊗F_p has rank at most one, equivalently its adjugate is zero. This rank criterion is also invariant under extension of the residue field. In the power basis the multiplication matrix and first adjugate column are
```
 [a   28c    28b]      A = (a+21c)^2 - b(21b+28c)
 [b  a+21c 21b+28c]   B = 28c^2 - ab
 [c    b    a+21c]    C = b^2 - c(a+21c).
```
If the rank is at most one then B=C=0. Conversely, if c≠0 and B=C=0, put r=b/c. We obtain a=c(r²−21) and r³−21r−28=0, hence
`Y(T)=c*(T²+rT+r²−21)=c*(T³−21T−28)/(T−r)`.
The two zeros are the other two roots, and the surviving value is at r by separability. If c=0, the equations force b=0, so only the zero element has rank at most one. Thus the exact *prime support* is the primes in `g=gcd(a,b,c)` plus the prime support of the primitive `gcd(B,C)` after removing every prime dividing both primitive b,c. For the faster GMP path, use the unnormalized coordinates: compute `h=gcd(B,C)` and strip all p≤n, then (only if h>1) take gcd with A using a,b,c reduced modulo h. This works because the adjugate commutes with multiplication by η (it is a polynomial in the Y multiplication matrix), so vanishing on 1 makes it vanish also on η and η². If h=0 handle the nonzero constant separately. In the common h=1 case only two large quadratic expressions and one large gcd are needed; neither the content nor A is computed at large precision. If the primitive gcd is zero, the primitive direction is a nonzero constant over Q (the cubic is irreducible); it supplies no primes. This is a squarefree support statement, not equality of prime-power exponents. Equivalently one can use gcd(P,e₂(Y)) from #504, where P=N(Y): e₂ is the sum of the three pairwise products, so if a coordinate is zero the remaining product must vanish too. The adjugate's first entry A here equals A_(#519) − 21 C, so the three-form supports agree identically. The old approach requires P of three times the coefficient height; the new input quadratics have about twice that height, without materializing P.

The β mark of #504 has squareclass `-2*(η+3)`: multiplying its numerator by its denominator gives `(1+η)(16+η−η²)/2=−2(η+3)` by the cubic relation. At a genuine rank-one prime, the product of the β signs on the two zeros is the sign on the surviving r, since Nβ=1. That sign is consequently
`Legendre(-2*c*(b+3*c),p)`,
and there can be no negative **two-label** parity contribution if it is +1. A value −1 only permits an internal marked pair, since exact depths still matter. If p divides g, track the three shifted parities; deleting a common p-power preserves the β product (Nβ=1) but can change the rational parity. Such content primes are never erased from the internal zero-cap unless they are known below-degree primes.

The genuine *below-degree* marked-pair control in #504 at p=379 gives, from the harmonic leading H_68 product over the actual 108 primitive roots, the coefficient tuple (94,241,294) mod 379, surviving label 15 with value 123, zero labels 83 and 281, and a negative paired sign. This confirms the sign convention without using either of the two β values as inputs. It is not evidence for an above-degree cancellation.

## The same two quadratics also recover the first angular digit

At a split rank-one p take the p-adic rational value r=b/c (not necessarily an exact root), q=a/c−r²+21, and δ=f(r), where f(T)=T³−21T−28. Then q=−C/c² and δ=(−B+rC)/c²; in particular the ideal (q,δ) is exactly (B,C) locally. If x,y are the two actual p-adic roots of f above the zero labels, then
```
Y(x)/c = q − δ/(x−r),  Y(y)/c = q − δ/(y−r).
```
Both denominators are units and their residues are distinct. Thus min(v_p(Y(x)),v_p(Y(y))) = min(v_p(q),v_p(δ)) = k. Unequal valuations of q and δ force both depths equal to k. If they are equal, at most one depth can increase. This does not require approximating the full cubic norm.

Write Q=q/p^k and T=δ/p^k modulo p. The product of the two leading units at depth k, divided by c², is
```
Q² + (3r Q T + T²)/(3r²−21)       (mod p).
```
Indeed the sum of the two reduced differences (x−r),(y−r) is −3r, and their product is f′(r)=3r²−21. A nonzero output certifies that both depths equal k and gives the pair's exact angular sign. Zero is exactly the deeper-root case and needs more digits. If q is the strictly shallower term the reduced product is Q²; if δ is the strictly shallower term it has the sign of f′(r). Other conductors and the surviving unit label are not included in this pair unit.

The full actual normalized harmonic values at p=379, computed independently through p² at all 108 primitive roots (n=3^40·7^(2b)), give:

| b | surviving label | Q | T | pair unit / c² | pair sign |
|---:|---:|---:|---:|---:|---:|
| 121 | 15 | 132 | 239 | 276 | −1 |
| 2 | 15 | 110 | 102 | 294 | +1 |

Both are the actual marked pair from #504; both relevant relative depths are one. This is a comparison with direct split-label products and interpolation, not a replacement for the full-discriminant angular units in #504.

## Remove the hypothetical even pairs with a single Jacobi symbol

This filter works without factoring the quadratic gcd. Suppose the content g=gcd(a,b,c) has no prime divisor above n. Let M be gcd(B,C) stripped of all primes at most n, including all their powers, and let H be M stripped further of all prime powers at primes dividing c. The content hypothesis can itself be checked by gcd(a,c,M)=1; C≡b² when c≡0. The supported case B=C=0 is a nonzero constant, which has no above-degree parity contributions if its content is n-smooth.

Each prime of H has exactly two zero labels and a surviving label; the unramified cubic E is cyclic, so a root r=b/c over F_p implies complete splitting. The jet formula shows v_p(H)=min(d₁,d₂), where d₁,d₂ are the actual two depths. Let J be the Jacobi symbol
```
J = (-2c(b+3c) / H),       J=1 if H=1.
```
The numerator is coprime to H: at a prime of H, c is a unit and r=−3 would contradict f(−3)=8. At each prime of H, M and H have the same exponent. Thus J equals the product of the signed contributions of the first min(d₁,d₂) valuation layers at *both* labels. Primes split in E but not in B have even depths by #504 and contribute +1 to J, so the symbol need not filter their residue classes.

Dividing the complete signed above-degree product of #504 by J therefore leaves **only primes of odd rational valuation of the isolated 189 norm**: for a pair, the two reduced depths after subtraction are (0,d₂−d₁), in suitable order, and only the larger-depth label can contribute; a one-label prime already has that property. In particular, a signed residual unequal to J certifies an above-degree prime with odd rational valuation even when the rough internal gcd is nontrivial. If J equals the residual, the test is inconclusive. This still cannot exclude external cancellation in the full discriminant. This conclusion concerns the exact pairs, not just two roots that vanish modulo p.

## Replay

- Native GMP arithmetic: `g++ -O3 -std=c++17 -pthread Yamamura/Research/check_189_rank_cap.cpp -lgmpxx -lgmp -o /tmp/check-189-cap`.
- Run `/tmp/check-189-cap 1701` (also 189 or 1750329). A fourth argument, after the worker count, writes the three GMP raw integers in power-basis order, scaled by 18³.
- Independent split-label replay: `g++ -O3 -std=c++17 Yamamura/Research/check_189_rank_cap_raw.cpp -lgmpxx -lgmp -o /tmp/check-189-cap-raw`, then `/tmp/check-189-cap-raw 1701 /tmp/coords` after `/tmp/check-189-cap 1701 4 /tmp/coords`. It reconstructs the reciprocal coefficients mod three different primes, enumerates all 108 order-189 roots, and independently compares the **three separate** 36-term products with the exact E coordinates. Optional trailing bounds scan split p≡1 (mod 189) by prime-product gcd; absence in such a scan does not exclude nonsplit primes or primes outside the range.
- `node Yamamura/Research/check_189_rank_cap_finite.js`: 9,104 independent modular cases (306 rank-one marked tests), the actual p=379 leading-band product, and both complete two-digit harmonic checks. A further 1,530 Hensel-lifted depth controls modulo p⁵ include 615 deeper cases and check the signed parity removal; a composite CRT control with modulus 223102515839034259 returns Jacobi −1. The Lean candidate in `Yamamura.Research.Conductor189RankCap` now compiles with Lean 4.36.0 with no `sorry`: kernel-checked zero-pair factorization, quadratic cut identity, beta polynomial identity, jet factor/pair identities, exact replay dimensions, and actual split-prime congruences. Signed layer removal using cubic jets, Jacobi symbol bridge, external conductor parity, and discriminant valuation bridge remain unformalized. PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.Conductor189RankCap` and `Yamamura.Target`; import/axiom audit clean).

### Observed exact controls

- Native GMP reproduces rough internal cap 1 at n=189, 1701, and 1,750,329. The last of these took 245 s with the baseline native calculation; the direct independent three-label comparisons passed at 1,750,519, 1,751,653 and 1,752,031. At n=1701, the final packed and raw-check sources reproduce cap 1 and direct label comparisons at 2269, 2647, and 4159.
- An independent native segmented replay recovered the two known #518 p≡1 mod 189 hits from 190,692 primes in (100M,500M], and directly checked all conductors and exact depth again. Compile `Yamamura/Research/check_189_rank_cap_local.cpp` as indicated in the file; pass `1750329 103418533` or `1750329 438521581`. The local checker requires gcd(n,p−1)≤20000 for its finite polynomial stage, and explicitly rejects larger cases.
- The expanded n=26,040,609 replay (`/tmp/check-189-cap 26040609 6 /tmp/coords`) was started; an output is not yet claimed here.

Remaining: external cross-conductor cancellation at the same forcing prime, and a uniform pointwise certificate. Neither follows from the internal result. First formal goal: match the explicit adjugate/rank and the scalar-clear support with #504's actual cubic norm and Hilbert bridge.

## Lean verification status

`Yamamura.Research.Conductor189RankCap` compiles under Lean 4.36 and is kernel-checked: zero-pair factorization at distinct labels, the quadratic cut evaluation, the beta polynomial identity at cubic roots, the angular jet factorization and jet pair identity `x + y = −r`, replay dimension arithmetic, and actual split prime congruences. Registered as graph node `conductor-189-rank-cap-input`. Signed layer removal through the single Jacobi symbol, the rough cap computation, and external conductor parity remain unformalized.
