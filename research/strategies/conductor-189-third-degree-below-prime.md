# A full exact lower-prime witness at the third conductor-189 control

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7575307091)), #504, #518, #520, #521. Mathematical research. The prior #504 established that the **relative β sign** from this below-degree station is +1. That does not make the rational discriminant square locally. This note checks every conductor and the first nonzero digit at this same prime.

At the actual odd square n=15309²=234365481 in strict Q3, let p=18584749 and z=3165781. We have p prime, p≤n<p², p∤n, and z of exact order 189. Set A=pF_n, G=(X^n−1)/(X−1), m=⌊n/p⌋=12 and H(X)=Σ_(j=1)^m X^(j−1)/j in F_p[X]. Only the multiples of p survive in the reduction of A, so A=(XH(X))^p modulo p. G is separable and excludes X=0. The computation reduces X^n−1 modulo H and takes the Euclidean gcd; H(1)=6698424≠0 and the resulting monic gcd is exactly X−3165781. Thus **there is only one possible positive-valuation derivative root across all conductors**, including nonsplit orbits. The stationary root has a simple lift as a root of G. Since A′=pG, evaluating A at the integer representative z gives its value at that lift modulo p² (indeed A′ is divisible by p as a polynomial).

## The remaining digit

Write n=mp+r (r=11348493), and S_t=Σ_(j=1)^t z^j/j in F_p. Splitting reciprocals by k modulo p gives the following exact expression in Z/p²:
```
A(z) =
 p + Σ_(j=1)^m z^(jp)/j
 + p [ S_(p−1) Σ_(b=0)^(m−1) z^(bp) + z^(mp) S_r ].
```
The two S values are 12306857 and 8230554. A forward reciprocal recurrence and an independent backward block reciprocal product give both values exactly. The upper contribution including p is 155580051837867 modulo p²; the lower bracket is 13552466 modulo p. Consequently **A(z)/p ≡ 3339100 mod p**, hence the lift has exact valuation one. The remaining lifts are units, so v_p(Res(G,A))=1; equivalently only the normalized conductor-189 norm has positive valuation at p.

Since the leading coefficient of F_n is 1/n, the discriminant is sign·n·Res(G,F_n). At this prime,
`v_p(disc(F_n)) = 1 − (n−1) = −234365479`,
an odd integer. Scaling to the integral polynomial D·F_n with D=lcm(1,…,n) gives valuation n, also odd. This proves nonsquareness of the actual rational discriminant at this one degree. It does **not** give an above-degree witness or claim that this is the first ordinary local witness for the degree.

## Full second-digit coverage, and infinitely many strict-Q3 squares

The same H over F_p is squarefree and factors as the linear factor X−z and one irreducible factor of degree ten. The exact degree profile is obtained by gcd with the successive Frobenius differences X^(p^j)−X, for j=1,…,11. The 3- and 7-primary orders in F_(p^10)^× do not grow from F_p^×, since p≡1 mod 21 and neither 3 nor 7 divides 10 (equivalently (p^10−1)/(p−1) is a unit at 3 and 7). A root of the degree-ten factor cannot have order supported on {3,7} or it would be in F_p. Hence z is the sole stationary root **for every n=3^a 7^b with 189∣n and top base-p digit 12**, not just the seed.

Let p^e≤n<p^(e+1) and write floor(n/p^(e−1))=12p+d. Work modulo p² at the order-189 Teichmüller lift; it is fixed by raising to p since p≡1 mod 189. In p^e F_n only the two denominator layers e and e−1 survive, plus the constant p^e. They give the same upper sum and lower bracket above, with d replacing r, and the constant p omitted when e≥2. The first normalized digit is therefore
```
2388558 + 5378148 S_d + [e=1]         (mod p).
```
Both the full reciprocal recurrence and independent bounded-memory block inversions enumerate all 18,584,749 possibilities for d, including d=0. There is **no zero at any d when e≥2**, and at e=1 the only zero is d=4976971. Thus the single stationary root has valuation one throughout the entire higher-exponent leading band, irrespective of the remaining digits. Consequently v_p(disc(F_n))=1−e(n−1), odd when n is odd. The computation of the first digit does not resolve the remaining e=1 exceptional window.

In particular take n_k=234365481·9^k=3^(14+2k)·7². Infinitely many k retain both strict Q3 and leading base-p digit 12. Here is an explicit prefix bound not requiring logarithm independence. Place the N+1 points k(log₂9,log_p9) modulo 1, 0≤k≤N, in a 320 by 576 rectangular grid. A maximal cell has at least ceil((N+1)/184320) points. Subtract the earliest index in that cell from all its indices. The resulting distinct k≤N have distances modulo 1 less than 1/320 and 1/576 from the seed phases. These changes stay within the strict seed windows: for base b and grid size M, the normalized value changes by at most n₀ log(b)/(M−log(b)); use log 2<7/10 and log p<17, and the integer margin inequalities checked in the replay. Any positive return has e≥2 since 9n₀>13p, while k=0 is certified above. Therefore **every prefix through N contains at least ceil((N+1)/184320) certified strict-Q3 odd-square degrees** in this single 3/7 tower. For a concrete nonseed example k=7473 works, and the checker enumerates the first nine hits through k=9286 using only exact integer comparisons.

This isolates a new explicit singular-prime family and a full digit window. No uniform selector for all Q3 degrees or above-degree cross-cancellation claim follows.

Replay `node Yamamura/Research/check_189_third_degree_below_prime.js`. The trial primality check is exhaustive through sqrt(p), the only all-conductor polynomial arithmetic has degree at most 11, and the two digit computations each cover the full p−1 reciprocal residues (both also sweep all possible second digits); no 234-million-term array is needed. Lean 4.36.0 now compiles `Yamamura.Research.ThirdDegreeBelowPrime189` with no `sorry`: kernel-checked below-prime anchor dimensions, valuation parity arithmetic, digit-sweep/tower dimensions, and exact replay dimensions. The finite-field stationary mask, degree-factor certificate, exact digit-layer bridge, strict-Q3 recurrence, and discriminant valuation bridge remain unformalized. PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.ThirdDegreeBelowPrime189` and `Yamamura.Target`; import/axiom audit clean). First formal step: lift the degree-11 mask and one-p-digit block identity to the repository discriminant statement without a change to the target.

## Lean verification status

`Yamamura.Research.ThirdDegreeBelowPrime189` compiles under Lean 4.36 and is kernel-checked: below-prime anchor dimensions (`15309² = 234365481`), odd valuation parity arithmetic for the negative discriminant valuation, digit tower dimensions for the `3^a · 7^b` family, and replay dimension arithmetic. Registered as graph node `third-degree-below-prime-input`. The H₁₂ field-factor certificate, exact two-digit layer bridge, and stationary census remain unformalized.
