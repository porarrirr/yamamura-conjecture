# Unramified odd nonsplit singular orbits in two more 11-adic bands

Let n=s² be an odd square, 11∤s, and let q=11^e, e>=1. In leading
band m, meaning mq<=n<(m+1)q, write A=q F_n. For m=6 and m=8,
the monic harmonic factor P_m= m H_m(X)/X modulo 11 is irreducible
of odd degree d=m−1, and the order T of its roots is as follows.
D is characterized by T|s² iff D|s.

| m | d | P_m (ascending coefficients, then leading 1) | T | D |
|---:|---:|---|---:|---:|
| 6 | 5 | 6, 3, 2, −4, −1, 1 | 80525 = 5²·3221 | 16105 |
| 8 | 7 | −3, 4, −1, 2, −5, 5, −2, 1 | 9743585 = 5·43·45319 | 9743585 |

In these two bands the actual discriminant valuation is exactly

    v_11(disc(F_n)) = −e(n−1) + d·1_(D|s).

Consequently every such degree with D|s has nonsquare discriminant,
without a unit hypothesis or any exceptional next digit. If D does
not divide s, the valuation is even; no unit-square claim is made.
This is a different nonsplit orbit from the order-three pair at 11
in #354, and from the odd-orbit rows at 61 in #368.

## Irreducibility, order and the two-layer check

In the quotient of F_11[X] by P_m, the class x of X satisfies
x^(11^d)=x; hence P_m divides X^(11^d)−X, which is separable.
The only possible irreducible factor degrees are 1 and d, since
d=5 or 7 is prime. Direct evaluation gives no linear root.
Thus P_m is irreducible. The exact order criterion checks x^T=1
and x^(T/l)≠1 for each prime l dividing T.

Use the unramified ring modulo 121 represented by
(ℤ/121)[X]/(the displayed monic lift of P_m). With x denoting
its generator, t=x^(11^d) reduces to x and satisfies t^T=1:
x^T=1 mod 11, and raising a principal unit to a multiple
of 11 kills it modulo 121. Thus t is the reduction of the
unique order-T lift of x. The independent checker also derives
it by the correction t=x·(1−(x^T−1)/T) modulo 121.

Among the critical nth roots, a root of P_m occurs precisely
when T|n; then the full orbit of d roots occurs and all other
critical values of A are units. These roots have lifts in the
unramified degree-d extension (11∤n). Choose the representative
z of the orbit so z^(11^(e−1)) reduces to the chosen t. The
other possibilities are its conjugates and have the same valuation.
Put b=floor(n/(q/11))−11m, with 0<=b<=10. Exact removal of indices
whose coefficient is zero mod 121 gives

    A(z) = 11·1_(e=1)
           + H_m(t^11)
           +11 Σ_(1<=j<=11m+b,11∤j) t^j /j            mod 121.

For both bands, all 22 cells (11 digits and two constant-term cases)
are divisible by 11 and nonzero modulo 121 in the integral quotient.
The Lean arithmetic computes the unblocked prefix; the independent
checker compares it to the block formula for the divided first digit

    H_m(t^11)/11 + H_10(t) Σ_(v=0)^(m−1) t^(11v)
                 +t^(11m) H_b(t)+1_(e=1)             mod 11.

Therefore every root in that orbit contributes exactly one to the
valuation, giving d if present. The factor n is an 11-adic unit and
the rest of the discriminant prefactor is 11^(−e(n−1)), completing
the valuation formula. Its odd parity when D|s uses d odd and n odd.

## Hard-quarter examples and remaining scope

For m=6, s=1336715 gives n=1786806991225 at e=11, hard dyadic
quarter k=40. For m=8, s=22127681535 gives n=489634290114379956225
at e=19, k=68. The checker also replays second, larger hard examples.
There are infinitely many hard degrees in each family: the
fractional parts of e·log_2(11) are dense (log_2(11) is irrational),
so the two windows have overlap of uniformly positive relative length
at infinitely many scales, and fixed odd multiples of D not
divisible by 11 occur among the corresponding square roots for
all sufficiently large such scales.

This does not settle degrees with D∤s, p dividing the root, or
arbitrary hard degrees. The finite quotient arithmetic is executable
in Lean, but the link from those computations to the abstract
unramified orbit/discriminant identity is the mathematical proof
above, not an integrated Lean theorem.

~~~sh
lake exe cache get Mathlib.Data.Nat.BinaryRec Mathlib.Tactic.NormNum.Prime
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/imports.json
python3 Yamamura/Research/check_eleven_odd_orbits.py
~~~

## Reflection gives a broad nonsingular family as well

Apply #214's square-exponent reflection to these concrete odd-degree
irreducible orbits. For a root x of odd order T,
G_(-n)(x)=−x^(-n) G_n(x); the norm of x is a square (odd order) and
the norm of −1 is −1 (odd degree, nonsquare at 11). Thus n and −n
have opposite normalized unit signs whenever T does not divide n.
This is the unit of the actual discriminant square class: the X
factor of H_m contributes 1, the scalar exponent is n−1 even,
and n and 11^(e(n−1)) are squares.

In band six, 38418²≡−1 mod 80525. Multiplication by 38418 on s
modulo 80525 pairs opposite signs. There are exactly 5 singular
root classes (16105 divides s), 40260 negative, and 40260 positive.
The odd-valuation result settles the 5 singular classes as well:
**40265 of 80525 root residue classes** in the unramified odd-square
sixth band have a witness at 11. This is a periodic-in-the-root
count in a specified band, not density among all hard squares.
The independent Python enumerates the complete histogram by a ring
multiplication determinant and also checks the sign negation for
every class. An exact unit example is s=14613443, e=13, k=47.

For band eight restrict s to multiples of U=43·45319=1948717.
Multiplication by 5846152 is 2 mod 5 and 1 mod U, and hence sends
s² to −s² mod T in this restricted set. Among the five residues
s=0,U,2U,3U,4U modulo T, the signs are 0,+,−,−,+. The singular
class s=0 again has odd valuation. No claim for the other
nonsingular residue classes in band eight is needed.
