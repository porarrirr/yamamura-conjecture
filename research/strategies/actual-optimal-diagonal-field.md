# Minimal real diagonal field and a genuine quadratic-blind depth-two defect

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7649302856).
Refs #719, #752 and #753. Mathematical exploration and an actual
counterexample to sufficiency of a local signature, not to the
Yamamura conjecture.

## 1. Sign separation when quadratic comparisons fail

Let \(d=\prod_i q_i^{a_i}\) be an odd conductor, \(q_i\) distinct
odd primes. In \(G=(\mathbb Z/d)^\times\), write \(G_2=\prod_i
C_{2^{e_i}}\) for the 2-primary factor, \(e_i=v_2(q_i-1)\),
and \(G_{\rm odd}\) for the complementary odd subgroup. Choose
generators in the 2-primary coordinates. Set
\[
  e=\min_i e_i,\qquad
  H=\langle (2^{e_i-e})_i\rangle\le G_2,\qquad
  F=\mathbb Q(\zeta_d)^{G_{\rm odd} H}.
\]
The diagonal is cyclic of order \(2^e\). Its unique nonidentity
involution has coordinates \(2^{e_i-1}\), precisely global complex
conjugation. Thus \(F\) is real and has degree \(2^{\sum_i e_i-e}\).
In particular \(H\cap G_2[2]=\{1,-1\}\).
This generalizes the pairwise quadratic field of #753, which
works when all \(e_i=1\). If a coordinate has \(e_i\ge2\),
its inversion is a square in \(G_2\), and *every* quadratic
character kills it; the higher-order diagonal condition does not.

The degree is minimal for this group-theoretic sign filter among
real 2-primary subfields. Indeed an eligible stabilizer
\(H'\le G_2\) contains global inversion and has it as its only
nonidentity involution. A finite abelian 2-group with one
involution is cyclic (each cyclic direct factor contributes one
independent involution). If its generator has order \(2^s\),
the involution's coordinate at each prime power is nonzero,
so each generator coordinate has full order \(2^s\).
Hence \(s\le e_i\) for all \(i\), and \(|H'|\le2^e\).

At an unramified rational prime \(p\) splitting in \(F\),
the 2-primary part of its Frobenius lies in \(H\).
If its absolute cyclotomic residue order \(f\) has 2-part
at least four, **every** branch depth of the relative harmonic
norm into \(F\) is \(0\bmod4\), by the local ideal norm formula.
If \(f\) is a power of two and \(f\le2\), then \(p\equiv\pm1\bmod d\).
More generally for arbitrary \(f\) with \(4\nmid f\),
only its 2-primary part is global \(\pm1\); we do not discard
the possibly nontrivial odd part. This last distinction matters
when no roughness bound on \(q_i-1\) is available.

Together with an actual modulus-\(d\) split gap this gives an
upper branch cut whenever the residue degree is a small power
of two. In the below-degree primitive case \(d=n\), the
\(\pm1\bmod n\) classes are excluded automatically for \(p\le n\)
and \(n>3\). Short unramified harmonic digits give \(f\le b-1\);
if all allowed small orders are powers of two, those primes
give the same mod-four cut. This is not a high-order or
lower-packet exclusion, nor a uniform witness.

## 2. Actual harmonic pairs with the same defect and opposite units

Use \(p=59\), conductor \(d=145=5\cdot29\), and the two
strict-Q3 odd-square degrees
\[
 n_1=1305^2=1703025,\qquad
 n_2=15532131605^2=241247112195039876025.
\]
They have maximal \(p\)-powers \(p^3,p^{11}\), respectively,
and leading digit \(b=8\). In both cases the entire actual
mod-59 critical gcd of the normalized harmonic digit is
\[
 h(X)=X^2+20X+17.
\]
More explicitly the gcd of \(H_8(X)=\sum_{j=1}^8 X^j/j\)
with \(X^n-1\) is this polynomial (it has no root 1).
The polynomial is irreducible mod 59; its roots have exact
order 145. Thus the only stationary contact is in this conductor
and consists of one degree-two Frobenius orbit.

In \((\mathbb Z/59^2)[X]/h\) the root of order 145
lifting \(X\bmod59\) is \(1947+1122X\).
It is obtained by raising \(X\) to the integer exponent \(59b_0\),
where \(b_0\) is the reduced inverse of 59 modulo 145. This kills the principal
59-kernel and is \(1\bmod145\). For \(a=3,11\), terms in
\(59^a F_n\) modulo \(59^2\) come only from
\(j=59^{a-1}m\) and have coefficient \(59/m\) when
\(59\nmid m\), or \(1/(m/59)\) otherwise. The constant
vanishes. Exact evaluation at the lifted root gives respectively
\[
  59(29+50X),\qquad 59(42+15X)\pmod{59^2}.
\]
Both divided digits are units in the quadratic residue
extension, so the single orbit has depth one and rational
norm valuation **exactly two**.

Here \(59\equiv-1\bmod5\), \(59\equiv1\bmod29\).
Since 5 and 29 are \(1\bmod4\), 59 splits in all three
quadratic subfields of \(\mathbb Q(\zeta_{145})\).
Each quadratic relative norm has depths \((2,0)\), up to
interchanging the two primes: the single actual orbit lies
above exactly one branch, with weight its residue degree two.
Thus the difference-two defect is genuine in **every**
quadratic projection of this conductor. The mixed involution
does not split in the optimal real degree-four diagonal
field. This does not make the actual positive valuation
disappear in the full cyclotomic norm: it rules out treating
it as a split column in the finer field.

The angular factors of the **full** rational stationary
norm at 59 can also be computed without expanding its
degree-\((n-1)\) critical polynomial. Let
\(G_0=(X^n-1)/((X-1)h)\). Compute \(G_0\bmod H_8\)
via exact division of the remainder of \(X^n-1\) by
\((X-1)h\), using modulus \(H_8(X-1)h\).
Independently compute the geometric sum \(G_n\) by binary
doubling modulo \(H_8 h\) and divide by \(h\).
The nonsingular contribution is
\(\operatorname{Res}(G_0,H_8)^{59^a}\) mod 59 with the
leading coefficient correction retained; the Frobenius
power leaves the residue unchanged. The singular contribution
is the norm of the corresponding divided digit mod \(h\).

| degree | nonsingular unit | singular unit | full normalized unit (mod 59) |
| --- | ---: | ---: | ---: |
| \(n_1\) | 31 | 4 | 6 (nonresidue) |
| \(n_2\) | 40 | 10 | 46 (residue) |

Changing from \(59^a F_n\) to \(L_n F_n\) multiplies the
full unit by a square since the critical degree is even.
The discriminant prefactor is a square at odd square
degree. Thus \(n_1\) is detected by 59 and \(n_2\) is
**locally square at 59**, even with the same actual
quadratic-blind difference-two defect. Independently 47
is a Band-2 nonsquare-unit witness for \(n_2\) (33 after
square factors). Neither is a counterexample to the
conjecture. In particular the local defect does not by
itself decide the angular class.

## Verification

Run python3 Yamamura/Research/check_actual_optimal_diagonal_field.py
(Python 3.12, FLINT 0.9, SymPy 1.14). Two independently coded
quadratic lifts and harmonic sums, both geometric-remainder
routes, exact CRT controls and the separate 47 witness pass.
The group test also includes the degree-32 field at
\((5\cdot13\cdot41)^2\), with an allowed order-four prime
and a rejected mixed involution. Lean checks the exact
diagonal inversion arithmetic, lifted torsion, normalized digit
sums and displayed square characters; the field/norm linkage
and resultant decomposition are the written proof.

Remaining: force an actual surviving valuation or nonsquare
unit at every prescribed degree. The minimal field removes
an inadequate sign projection but does not establish the
noncancellation in its remaining sectors.
