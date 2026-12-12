# An isolated full-band cancellation class with unequal Hasse signs

Research for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7655511630). The polynomial is the actual constant-one (F_n), never a shift. This narrows the possible proof of the simultaneous obstruction in [#693](https://github.com/porarrirr/yamamura-conjecture/pull/693). The pair ((-,+)) was already known at isolated primes of other types (#695, #809). This is an actual counterexample **inside the single full-band rational two-inverse-pair class**: opposite-orientation deeper lifts do occur. This is not a refutation of the full two-product test or of Yamamura.

## Full-band third digit

Let (p) be odd, (p
mid n), (P=p^
u), (
uge3), and let the three leading base-(p) digits of (n) be ((p-1,t,g)). If (eta
e1) is a Teichmüller (n)-th root in an unramified local field, write (z=eta^{P/p^2}), (y=z^p), (x=y^p); use the same notation for the residues where only precision (p) is needed. Define
[
 S_j(u)=sum_{i=1}^j u^i/i,quad D_j(u)=sum_{i=1}^j u^i/i^2,qquad
 A(x)=sum_{a=0}^{p-2}x^a,quad C(x)=sum_{a=0}^{p-2}a x^a.
]
Take a stationary contact (S_{p-1}(x)equiv0mod p), so the analogous sums at (y,z) also vanish modulo (p). Then the exact normalized value modulo (p^3) is
[
egin{aligned}
 P F_n(eta) equiv{}& S_{p-1}(x)+p A(x)S_{p-1}(y)-p^2 C(x)D_{p-1}(y)\
 &+p x^{p-1}S_t(y)+p^2x^{p-1}D_t(y)+p^2x^{p-1} y^t S_g(z).
end{aligned}
]
To see this, discard the constant and every denominator of valuation less than (
u-2). At valuation (
u) the result is (S_{p-1}(x)). At valuation (
u-1) use (1/(ap+i)equiv i^{-1}-ap,i^{-2}mod p^2), summing (p-1) full blocks and a tail with (a=p-1). At valuation (
u-2) every full length-(p) block vanishes because (S_{p-1}(z)equiv0); the last tail starts at the power (x^{p-1}y^t). In particular the factor (y^t) in the third digit cannot be dropped.

Inversion also gives, writing (S=S_{p-1},D=D_{p-1},L=sum_{1le j<p}u^j/j^3),
[
 S(x)+x^pS(x^{-1})equiv-pD(x)-p^2L(x)pmod{p^3},qquad
 D(x)-x^pD(x^{-1})equiv-2p L(x)pmod{p^2}.
]
Both are termwise expansions under (jmapsto p-j). These formulas do not assert nonvanishing at depth three.

## Complete first angular obstruction for one class at 83

At (p=83), suppose there are exactly the four nontrivial rational stationary roots
[
 (9, 75, 37, 31)=(x, 1-x, x^{-1}, (1-x)^{-1})
]
and the band is full. All four have order 41. These are exactly the contacts for every full-band (41^E): the finite log (S_{82}(X)) meets (X^{41}-1) at (X=1) and these four roots, and all roots of (S_{82}) lie in (mathbf F_{83^{22}}). A primitive (41^2)-th root has residue degree 41, and higher (41)-power degrees are multiples of 41, so cannot occur. The code checks the stronger polynomial period used in the certificates below.

Among all 83 second digits, **only (t=64) gives two or more first-angular zeros**, and there the four angles modulo 83 are ((0,23,33,0)). If the determinant is locally square at any other digit, the total valuation is even and at least three depths are one; hence all four depths are odd. The twist ratio is then the character of (x(1-x)), positive since that value has odd order. Thus a square with unequal signs is impossible at every (t
e64), without a bound on the fourth depth. At (t=64), the third digit can deepen just the last orbit, and only at (g=8); for all other (g) the depths are exactly ((2,1,1,2)). This is the opposite-parity orientation required, not just two angular zeros of unspecified parity.

## Actual fixed-coefficient anchors

For (n=(41cdot95941603)^2=15473253984018352729) and (n=41^{925498}), both strict Q3, the full (83)-band diagnoses are:

| (n) | (
u) | (g) | regular normalized norm | four leading units | total leading unit | separate local witness |
|---|---:|---:|---:|---|---:|---|
| ((41cdot95941603)^2) | 9 | 0 | 49 | (67,23,33,24) | 51 | (p=7), no contact, unit 3 |
| (41^{925498}) | 777783 | 33 | 1 | (71,23,33,14) | 59 | (p=19), no contact, unit 10 |

For finite-field resultants, let (J) be the monic four-contact polynomial and (B) the monic form of (S_{82}), with leading scalar (c). The regular normalized norm is
[
 c^{n-1-deg J}operatorname{Res}!left(B,rac{X^n-1}{(X-1)J}ight).
]
It can be evaluated in the quotient by ((X-1)JB), using the checked unit period (83(83^{22}-1)) on its nonzero-root quotient. The analogous formula with (J=1) checks the outside witnesses. The valuation is (2+1+1+2=6); the two total units 51 and 59 are squares modulo 83. Since (n) is an odd square, the unweighted trace determinant is a square. Scaling from (PF_n) to (LF_n) multiplies the determinant by a square and does not change either Hasse sign at a square determinant (rank (n-1) is divisible by 8). By the tame Hilbert formula of #693 the first sign is
[
 chi_{83}(-23cdot33)=-1
]
because these are the two odd-depth split lines. Twisting by (1-X) changes it by
[
 chi_{83}((1-75)(1-37))=-1,
]
so the second sign is (+1). The independent unit witnesses are both nonsquares and hence neither anchor has square rational discriminant.

The second anchor gives infinitely many actual examples with the same split pattern and independent witness. On even exponents in a suitable arithmetic progression through 925498, (41^E) keeps both verified finite-field periods modulo the required moduli: on the factors coprime to 41 take the multiplicative order; on the 41-parts the anchor already lies beyond saturation. The dyadic quartile, first three base-83 digits, and first base-19 digit are strict open conditions on the fractional logarithms. The progression returns arbitrarily close to its anchor in ((mathbb R/mathbb Z)^3) by compactness of the closure of its cyclic subgroup. At the split 83 roots there is no Frobenius orientation dependence. Thus the same local square and ((-,+)) coexist with a separate nonsquare at 19 along an unbounded strict-Q3 tower.

## Reproduction and limit

Run `python3 Yamamura/Research/check_full_band_unequal_signs.py` using python-flint 0.9. It checks 64 independent directly summed lifts, the 83 second digits and 83 third digits at the exceptional second digit, and both fixed-coefficient anchors. The Lean kernel checks the unique double zero of the first angular words, angular residues at 64, the small strict-Q3 inequality, and the sign arithmetic at the composite anchor. Local trace interpretation, precision grouping, resultant transfer and recurrence are written arguments, not kernel formalizations.

The endpoint-digit exclusion of #820 remains valid, but **no prime-by-prime upgrade that would force equal signs just from local squareness and isolation of a two-pair full-band class can work**. A genuinely global restriction must couple opposite-orientation sites across primes or force a rational witness outside the collision set. No claim is made that all cancellation sites in either anchor have been located or are all locally square.
