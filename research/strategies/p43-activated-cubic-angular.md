# Activate the p=43 cubic stations and rescue even valuation by the angular unit

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7575567548)), #199, #498, #523/#524. Mathematical research. #199 isolated these three genuine odd-order cubics but left their lifting unresolved when 631 divides n. This draft gives their exact depth and fully decides the quadratic unit in band 6 when both the linear and cubic station are active.

## Complete first digits of the three cubics

For p=43, p∤n, e≥1, let m=floor(n/p^e), d=floor(n/p^(e−1))−mp, A=p^e F_n. Use the conventional H_m(X)=Σ_(j=1)^m X^j/j. The irreducible cubics C in the finite H_m are listed by coefficient order:

| m | C (constant first) | exact root order |
|--:|---|--:|
| 6 | (22,11,27,1) | 13251 |
| 16 | (29,21,11,1) | 39753 |
| 22 | (37,36,14,1) | 5679 |

The checker extracts the degree-three layer with gcd against X^(43³)−X after removing all linear factors, locates the named cubic by division and power tests, and independently confirms irreducibility and exact order (the prime factors are 3,7,631 as applicable).

In R=(Z/p²Z)[X]/C put ω=X^(p³); it lifts X mod p and is an exact root of unity of the same odd order in R (checked by powering). At an actual derivative root lift, choose its conjugate so the top exponent z^(p^e) is identified with ω. The next exponent is then ω^(p^-1)=ω^(p²) in this unramified cubic ring. In this coordinate choice
```
A/p mod p =
 (Σ_(j=1)^m ω^j/j)/p
 + Σ_(j≤mp+d, p∤j) (ω^(p²))^j/j
 + [e=1].
```
The division by p is after the common mod-p zero, and only the top sum needs precision p². An equivalent direct evaluation uses z^(p^e) and z^(p^(e−1)) without changing the root; its quotient differs by Frobenius, which preserves the residue norm. Neither digit is zero at any of the 43 options for d, for any of the three cubics, for e=1 or e≥2. Thus whenever an activated cubic's order divides n, its actual norm valuation is exactly 3 and its parity bit is 1. This adds the missing cubic terms to #199, rather than assuming 631∤n. The deeper linear possibility at m=22,d=3 is not decided by this new cubic calculation.

## Full local squareclass in the activated band m=6

Suppose n is odd and 13251∣n. The full leading H_6 is X(X−17)(X+17)C/6. The only activated derivative roots are the root 17 of order 21 and the three conjugate roots of C. Here X=0 is not a derivative root and −17 has order 42, which cannot divide odd n. The degree-four stationary polynomial is S=(X−17)C. Both the linear root and the cubic have exact depth one at all d, so v_43(disc F_n)=4−e(n−1) is even. This even parity does **not** determine the local squareclass.

The leading regular product mod p is, up to a square, the product of (G_n/S)(ξ) over the six roots ξ of H_6. Swapping the two resultants introduces no sign and the leading scalar of H_6 is raised to an even power. At 0 the term is 1/S(0); at −17 it is −2/[(-18)S(-17)]. At the four activated roots the term is G'_n(ξ)/S'(ξ)=n/[ξ(ξ−1)S'(ξ)]. The n^4 factor is a square. The four ground-field contributions after dividing the cubic part by its finite-field norm are 10,36,36,4, with product 25. Thus the total angular unit is square-equivalent to 25 times the two known first digits (taking the residue norm of the cubic digit).

For e≥2 the exact **nonsquare** second digits are
```
0,2,4,6,8,9,12,13,15,17,20,21,22,24,25,26,27,29,34,40,41,42.
```
The e=1 list is also printed with its own constant; all omitted digits give local squares. Two actual strict-Q3 odd squares with 631 active have opposite units even though both valuations are even:

| n | d | angular unit (one representative) | local square? |
|--:|--:|--:|---|
| 1652116910409 | 3 | 21 | yes |
| 1791183399201 | 25 | 33 | no |

The replay independently obtains the regular product for each actual n: reduce X^n−1 modulo H_6·(X−1)S, divide exactly by (X−1)S, and take the determinant of multiplication in the H_6 quotient. The cubic digit norm is also checked by a separate multiplication determinant and the direct Frobenius coordinates, at e=1,2,3 for all next digits (387 layer controls).

## Infinite strict-Q3 family with even valuation and nonsquare unit

Start from the nonsquare unit seed n₀=1791183399201 and take n_k=n₀·9^k. The active cubic order and the linear order stay divisors. Second digits 24 through 27 all give nonsquare angular units (even valuation), and the seed sits strictly inside that window. A simultaneous return of k(log₂9,log₄₃9) to within 1/12 and 1/1024 modulo 1 retains strict Q3 and this whole angular window; the elementary bounds log 2<7/10 and log 43<4 give verified strict margins. A most-populated cell in the 12×1024 grid on the first N+1 points yields at least ceil((N+1)/12288) distinct return differences, with no logarithm independence assumption. The replay verifies k=77 directly, in addition to the seed.

Replay `node Yamamura/Research/check_p43_activated_cubic.js`. Lean 4.36.0 now compiles `Yamamura.Research.P43ActivatedCubic` with no `sorry`: kernel-checked opposite angular-unit Euler certificates, active-conductor divisibility, coactivation depth arithmetic, and exact replay dimensions. Unramified cubic digit lifts, finite-field resultant masks, angular-product computation, strict-Q3 recurrence transport, and the discriminant bridge remain unformalized. PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.P43ActivatedCubic` and `Yamamura.Target`; import/axiom audit clean). First formal goals: the unramified cubic first-digit formula and the regular determinant quotient. No universal pointwise selector follows. Target/result/route/graph/workflows/verifier unchanged.

## Follow-up: complete coactivated band-22 parity

For an odd square n in leading p43 band 22 with both orders 7 and 5679 dividing n, e≥5 follows from the least possible square root 13251. The new cubic computation always contributes degree-three valuation three. Independently replay the formerly classified linear branch at z=16, using the reciprocal period ord(z)·p^h and the vanishing of each full period (CRT separates residue mod p^h from the geometric powers). With the next digits d1,d2,d3,d4, the linear depth is:

- one if d1≠3;
- two if d1=3 and d2≠31;
- three if (d1,d2)=(3,31) and d3≠9;
- four if (d1,d2,d3)=(3,31,9), for all 43 d4.

The surviving prefixes correspond to 40838 then 1756043, followed by no further lift. This credits #199 for the earlier linear tree; its combination with the now-proved cubic depth gives an **exact new odd valuation criterion** in the second and fourth rows. Any additional even residue orbit contributes even valuation.

An actual strict-Q3 coactivated seed is n=690628869²=476968234696219161, e=10, top digits 22,3,0. The independent full stationary polynomial is [10,20,27,41,1] in ascending order, the linear digit at depth two is 20, and the exact total rational discriminant valuation is −4769682346962191595. The phases of base 2 and 43 have strict integer margins; the 3-leading-digit window therefore recurs in n·9^k, yielding at least ceil((N+1)/9434602) positive-or-seed witnesses in each prefix. The cubic and linear divisibility persist in this tower. Replay the additional `node Yamamura/Research/check_p43_band22_coactivation.js`; exact run PASS; the same finite Lean arithmetic kernel certificates are included as above.

## Lean verification status

`Yamamura.Research.P43ActivatedCubic` compiles under Lean 4.36 and is kernel-checked: opposite angular unit certificates (`21` vs `33`) at the two strict-Q3 controls, active conductor arithmetic for the `13251`-divisible band-6 even valuation, band-22 coactivation dimensions, and replay dimensions. Registered as graph node `p43-activated-cubic-input`. The exact unramified p² depth proofs, complete angular product computation, and varying-prime selection remain unformalized.
