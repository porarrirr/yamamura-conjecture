# Cyclotomic angular projection: mixed ramification and odd witness extraction

Refs #1, [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7576800840),
#532 and #535. The congruence of #535 is prior work. This is a Lean
formalization of that route, not a new universal squareclass claim.

For an integer N>0, write U_q(N)=N/q^v_q(N). For any nonzero
integral ideal I of a cyclotomic field of conductor d, and q^b|d,
the theorem is

    U_q(absNorm I) = 1 mod q^b.

It also holds for the absolute norm of a nonzero algebraic integer.
No ramification restriction is imposed. A stronger componentwise
statement is formalized: for each rational prime r distinct from q,
the *whole r-primary part* of absNorm I is separately 1 modulo q^b.
Thus arbitrary complete rational-prime components may be removed
after the q-part, without changing this congruence. Removal of an
arbitrary portion of an exponent is not valid.

**Reason.** At any rational prime r, let m=d/r^v_r(d). Mathlib's
cyclotomic inertia theorem gives f=ord_m(r), including when r divides d.
The norm of each prime ideal over r is r^f. Factor integral ideals to
obtain f|v_r(absNorm I). If r≠q then q^b|m, so exact reduction from
Z/mZ to Z/q^bZ takes r^f to 1. Multiplying all prime-ideal contributions
apart from those at q proves the angular assertion. Zero ideals are
excluded from that assertion, although the formal exponent theorem
works with the library's convention factorization(0)=0.

**Use in the odd-square question.** Use integral harmonic coefficients
by clearing denominators with the same L=lcm(1,…,n). If
A=L F_n and R_d=|Res(Φ_d,A)|, this is the absolute integral norm of
A(ζ_d). To compute the normalized product of the R_d modulo q^b,
omit all conductors divisible by q^b. If the retained product's
normalized residue is a nonsquare, Lean's extraction theorem gives
a prime r≠q, itself nonsquare in that residue ring, with odd
valuation in the **full** product. In particular this extraction
does not mistake an odd exponent of a single conductor for an odd
exponent of the total. The argument is that square residues and even
powers are squares, so the prime factorization of the normalized
integer could not give a nonsquare without a prime of this type.
These product/extraction lemmas are independent of how the concrete
residue was computed. The equality between the harmonic resultant
and the integral norm is the standard monic cyclotomic root product,
used here in prose. No assertion is made that a suitable q or a
negative angular sign always exists.

**Exact independent arithmetic checks.** Python/SymPy computes the
integer cyclotomic resultants from the original harmonic coefficients
for n=9,15,21,45,49,75,147. It strips complete q-powers, carries out 84
product-vs-retained-product comparisons (q=2,3,5,7 and b=1,2,3),
and recovers the sharp control n=d=147: the 7-normalized unit is 1
modulo 49 and 246 modulo 343. In particular the general theorem cannot
replace the conductor's q-exponent by that exponent plus one.

Remaining: prove that an adaptive character choice forces an odd
prime on every remaining Q3 odd square, or obtain a different global
obstruction, including the all-even case. Higher q-adic precision
alone does not make a square unit at an odd prime nonsquare.

Replay:

```sh
python3 Yamamura/Research/check_cyclotomic_angular_norm.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

## Lean verification status

`Yamamura.Research.CyclotomicAngularNorm` compiles under Lean 4.36 and is kernel-checked: inertia degree equals tame order in cyclotomic fields, ideal norm factorization divisibility, the prime ideal angular congruence — positive q-normalized absolute norm is `1 mod q^b` when `q^b ∣ d`, including mixed ramification, the ideal-level and primary-component versions, and the selector bridge extracting a nonsquare-residue prime with odd valuation. Registered as graph node `cyclotomic-angular-norm-input`. The harmonic resultant-to-norm identification and the existence of a suitable q at every Q3 odd square remain unformalized.
