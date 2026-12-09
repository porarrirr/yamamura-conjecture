# Two full hard dyadic quarters at each 11-adic scale

Refs #1 (target/exploration), #202 (actual normalized resultant), #350/#353 (verified low bands and one full quarter), #354 (band-five singular classification). New: exact nonsingular progressions for bands 6–9, an exhaustive band-ten unit-character obstruction, and a two-quarter scale theorem.

Put P=11^e, e>=1. Every scale [2P,10P) contains at least two consecutive full hard dyadic quarters. For each of these two quarters the argument below constructs, for every e>=20, a nonempty arithmetic progression in the square root whose degrees lie in that quarter and have actual discriminant nonsquare in Q_11. It does not certify all square degrees in either quarter or all hard quarters along the full number line.

## Exact small polynomials and progressions

Let U_m(X)=m sum_{j=1}^m X^(j-1)/j in F_11[X], the monic part of the degree-m harmonic band polynomial. Set G_n=(X^n-1)/(X-1). For odd square n=s² in mP<=n<(m+1)P, 11∤s, a nonzero nonsquare Res(U_m,G_n) is an actual 11-adic nonsquare witness: the p^e normalization has even exponent, the scalar and X factor do not affect the character, and n and the discriminant sign are squares. This is the bridge used in #202/#353.

| m | exact root orders in U_m, with multiplicity | sufficient period M for odd s | s mod M | resultant modulo 11 |
|---:|:---|---:|---:|---:|
| 2 | 5 | 110 | 3 | 6 |
| 3 | 5,1 | 110 | 3 | 8 |
| 4 | 5,120 | 1320 | 3 | 6 |
| 5 | 5,5,3 | 110 | 5 | use odd valuation from #354, not a unit sign |
| 6 | 80525 | 1771550 | 5 | 8 |
| 7 | 2,5,1,665 | 14630 | 3 | 10 |
| 8 | 9743585 | 214358870 | 3 | 10 |
| 9 | 5,5,885780 | 9743580 | 3 | 8 |
| 10 | 1,3,60,6,60 | 660 | none | all nonsingular signs positive |

The period includes 2 and 11 to retain oddness and the identity value G_n(1)=n. For each nonidentity root alpha, G_(s²)(alpha)= (alpha^(s²)-1)/(alpha-1), so s modulo the root order suffices. Compute the values in irreducible field factors and multiply their residue characters; signs on repeated factors are kept, including zeros. The checker independently obtains them by the Euclidean resultant of U_m and G_(s²) mod U_m using binary geometric doubling. For band 5 the assumption s≡5 mod110 makes 5|s and 11∤s; #354's odd-valuation claim is an explicit paper dependency here, not a fully integrated Lean endpoint. For band 10 the 300 odd residue representatives modulo 660 with 11∤s give 200 positive, 100 zero, 0 negative. The zeros are not classified; a leading-residue zero is not evidence of a local square.

Exact sample hard degrees in the new progressions (not claims of new global finite coverage):

| m | e | s | n |
|---:|---:|---:|---:|
| 6 | 15 | 164754155 | 27143931589764025 |
| 7 | 13 | 15551693 | 241855155166249 |
| 8 | 19 | 22293322483 | 496992227331033285289 |
| 9 | 16 | 662563443 | 438990316000014249 |

## Geometric cover and root supply

Take Q to be the first power of 2 with Q>=4P/3. Then Q<8P/3; both Q and 2Q lie in [4P/3,40P/7], so the two hard quarters [3Q/2,7Q/4) and [3(2Q)/2,7(2Q)/4) lie completely inside [2P,10P). Either quarter has length at least P/3 and less than 10P/7. It can intersect positively at most three of the length-P bands. Thus one of those intersections has length at least P/9. Passing to square roots of its interior gives an open interval of length at least sqrt(P)/(18 sqrt(10)). Its selected residue modulus is at most M_max=214358870. Since 11^20 > 3240 M_max², the interval is longer than M_max for every e>=20 and contains a member of the desired odd residue class. In fact an open interval contains at least max(0,floor(length/M_max)-1) such roots. The branch can be chosen separately for the two quarters; there is no claim of one shared class across all bands.

## Replay

`node Yamamura/Research/check_eleven_upper_scale_cover.js` passed in hosted V8: exact factor/order calculation, 2700 independent resultant comparisons, the full band-ten period, 250 scale sanity checks, four explicit new progression seeds. Lean 4.36.0 now contains `Yamamura.Research.ElevenUpperScaleCover`: kernel-reduced exact scale inequality `11^20 > 3240 M_max^2`, exact squares, band positions, hard-quarter positions for the four explicit progression seeds, and residue-modulus lcm controls. The finite-field factor/order certificates, resultant sign enumeration, geometric interval proof, actual bridge, and #354's not-yet-integrated valuation case remain unformalized. Local verification: PASS hosted V8 replay (2700 independent resultant comparisons, full band-ten period, 250 scale sanity checks, four explicit seeds); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: certify the four new nonsingular factor/order rows and the two-quarter inequality, then use the verified actual bridge and #354's not-yet-integrated valuation case. No Target/Result/graph/route/workflow edits. Pointwise witness existence for an arbitrary prescribed hard square remains open.

## Lean upper band order input

`Yamamura.Research.UpperBandOrderInput` kernel-checks the first formal goal inputs: exact nonsingular factor/order residue rows in `ZMod 11` (`2^10 = 1`, `2^5 = 10`, `3^5 = 5^5 = 1`, `7^5 = 10`) and the two-quarter scale inequality `4·(2·11^e) ≤ 10·11^e` with strict upper containment. Registered as graph node `upper-band-order-input`. The nonsingular residue periods in bands 6–9, geometric-scale controls, and linkage of the band-five paper valuation remain unformalized.
