# All dyadic and ramified quadratic probes can be masked at one actual inert place

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7663261846), #796, #851, #858, and #864. This is an exact limitation of the common imaginary projection, not a counterexample to the fixed target.

## Complete probe identity

Let q be a prime congruent to 23 modulo 24 and let n=q^(2a) lie in the strict third binary quartile. Write E=Q(sqrt(-q)), let S be the two dyadic places and the unique place over q, and let gamma be the signed projected *actual* harmonic product in #864. In particular gamma has the unramified nonsquare unit class 5 at each dyadic place and is a nonsquare unit at the q-place. For every t in E* with valuations zero away from S, write v0,v1,w for its three S-valuations (normalized uniformizers; negative valuations allowed). The product of Hilbert symbols (gamma,t) over the odd places other than q is (-1)^(v0+v1+w). Indeed the two dyadic signs are (-1)^v0 and (-1)^v1, the ramified sign is (-1)^w, and the complex place contributes +1. This uses quadratic Hilbert reciprocity and its tame odd-prime formula (see [Milne, Class Field Theory](https://mathweb.ucsd.edu/~csorense/teaching/math204B_W19/Milne_CFT.pdf)).

Suppose an odd rational prime p is inert in E, with (2/p)=(q/p)=-1, and the actual gamma has odd valuation at the sole ideal above p. Then **this one place supplies the entire forced sign for every such t**. The exact reason is
~~~text
χ_{p²}(t) = χ_p(N_E/Q(t))
          = χ_p(2^(v0+v1) q^w)
          = (-1)^(v0+v1+w).
~~~
Here reduction commutes with the norm at an inert prime, and the field norm is positive and has the displayed rational valuations by the residue-degree formula. The place contributes this residue character once by oddness of v(gamma). Every remaining odd place away from q and p therefore has aggregate product +1, simultaneously for the *entire* S-unit group. This does not require that the remaining places individually have no contacts. The same masking can occur even when the rational discriminant is a local square at p; the following arithmetic establishes precisely that.

## Actual harmonic example

Take q=167, p=1669, and n=167^112190. Both are prime, p≡−1 mod167 but not mod167², p≡5 mod8, and (167/p)=(-167/p)=−1. The exact Q3 exponent is k=828377, and the two actual base-1669 leading digits are (1668,4), with leading exponent e=77383. Let H_b=sum_{i=1}^b X^i/i over F_p. The exact gcd of H_1668 and X^(167²)−1 is
~~~text
(X-1)(X²+903X+1).
~~~
The root 1 is excluded from the discriminant product. The irreducible quadratic J has order 167, not 167². Higher q^j have residue degree 2q^(j−1), which exceeds 1668 for j≥3. There is therefore only one stationary Frobenius orbit in the entire discriminant product, and it lies in K_1=Q(zeta_167). Its residue degree over E is one; it contributes the sole positive valuation to the projected gamma at the inert place, after harmless rational normalization. More specifically, L/p^e is a p-unit, so this normalization does not change that valuation.

Write b=1668, c=4 and let y=z^(p^e) at a stationary Teichmüller root. The polynomial at that root before dividing by p is congruent modulo p² to
~~~text
sum_{i=1}^b y^i/i + p sum_{1≤i≤bp+c, p∤i} y^(−i)/i.
~~~
This follows by keeping the terms whose denominator has p-depth e or e−1, and using p≡−1 mod q on the order-q subgroup. All stationary roots are unramified, and the lifted value of y is computed in the mod-p² quadratic algebra by raising the residue representative X to p², which kills its principal-unit part and fixes the residue. The divided digit is 944+735X, with residue norm 1101, so each of the two conjugate contributions has depth exactly one. The total normalized rational depth is exactly two. The nonstationary product is 360 and the full normalized unit, including n, is 1287, a nonzero square mod1669. Thus the rational discriminant is locally square at 1669 even though this place supplies every negative {2,q}-supported probe product.

For the regular product, if D=(X−1)J then the product is Res((X^n−1)/D,H_b). It equals Res(H_b,(X^n−1)/D) because deg H_b is even (also n−deg D is even here). Reduce the geometric quotient using its remainder mod H_b, retaining the leading-coefficient power. Primary factor periods for H_b D allow the exponent n to be reduced before computing the remainder; the X-primary component only requires the reduced exponent to be large enough. The script compares the built-in resultant with an explicit Euclidean-remainder evaluation, and the two-digit computation with a literal sum of bp+c indices.

A nearby phase at n=167^173294 (k=1279551, e=119530, c=203) has the same stationary set and depth, but divided digit 223+1611X and normalized unit 1575, a nonsquare. Parity and all S-unit probe signs therefore do not determine the rational local unit. At the first seed, the independent prime 19 misses every stationary root, has leading digit 4 at exponent 195007, and gives full normalized unit 12, a nonsquare mod19. Consequently that actual global discriminant is still nonsquare.

Each phase recurs infinitely. Fix a progression of a preserving the powers q^(2a) modulo the prime-to-q parts of the exact regular-product periods. For the q-primary parts, the seeds already exceed the saturation thresholds. Multiples of the progression step give arbitrarily close simultaneous returns in the rotations 2log_2(q), 2log_1669(q) (and 2log_19(q) for the first seed). These preserve all the strict leading-digit intervals at the original exponents; the exponent changes do not enter the formulas. No independence of the logarithms is assumed.

## What escapes the lost probes

At the square-local seed, at least one **other** unknown odd prime P has odd rational valuation, splits in E, and satisfies (19/P)=-1. One way to deduce the simultaneous restrictions is to apply reciprocity over E to t=19. Since gamma is a unit and its norm a nonsquare unit at 19, the product above 19 is −1; the dyadic and q-place products are +1. Inert primes outside 19 cannot contribute because 19 is rational, and at split primes their combined contribution is (19/P) raised to the sum of the labelled valuations. This shows explicitly how the additional angular reflection escapes the saturated probes, but does not locate P or give a uniform angular selector.

Replay with Python 3.12 / python-flint 0.9.0:
~~~sh
python3 Yamamura/Research/check_inert_two_mark_test.py
lake env lean Yamamura/Research/InertTwoMarkTest.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py --report /tmp/inert-probe-imports.json
~~~
Lean checks the parity identity, listed finite Euler symbols and divided norm arithmetic. The Hilbert argument and large-degree harmonic/number-field links are written mathematics and external exact arithmetic, not a formal Lean theorem. In particular the unresolved universal obligation is not moved to a verified endpoint: for every prescribed strict-Q3 square, find a rational odd valuation or angular nonsquare, not merely an odd place after projection.
