# A marked, opposite-label collision with the same stationary derivative

Refs #1, #336, #659, #661. **Rejected shortcut:** the
stationary derivative, leading 2- and 3-adic data, and
present signed profile restrictions force projected
coefficient content to be free of marked opposite-label
support, with no use of the actual constant 1.

Take q=79, n=q²=6241 (strict dyadic Q3), and replace the
constant term of F_n by t=568057. The derivative remains
S_n. Because t≡1 mod24, the leading normalized 2- and
3-adic bands and the normalized reductions modulo 8 and
3 used by the content condition agree with the actual
polynomial. The ramified normalization modulo q still
keeps only the n-th coefficient.

At p=37447=6n+1, with p checked prime, the exact complete
singular gcd on nonidentity n-th roots is
X²+948X+20879, with roots 27003=729^25 and
9496=729^453 mod p. The generator 729 has order n;
the two roots are upper-conductor, and their exponents
mod q are respectively a quadratic residue and
nonresidue. Their actual Teichmüller depths are both one,
with divided digits 21462 and 14890. Thus p divides the
upper imaginary quadratic content in the shifted model.
The mark is genuine: (79/p)=−1, and p≡7 mod8 conforms to
the positive-sign q≡7 mod24 content case of #661.

Removing the two singular linear factors from S_n gives
the regular resultant residue 28664. Its product with
the two divided digits is a nonzero square modulo p:
the full p-adic discriminant squareclass is square at
this prime (normalized valuation is two, and since n is
an odd square the other rational factor is square).
No assertion is made about global squareness of this
shifted example. The opposite labels are **within** the
upper packet, not the cross-conductor shifted collisions
of #336. The actual constant-one content at the same
degree is 1, and is not contradicted. At this very
prime the actual nonidentity gcd is 1 and the actual
full resultant residue is 15325, a nonsquare unit.
Thus the shift changes an actual angular witness into
a square local class with paired positive depths.

Replay the function shifted_opposite_control in
\`Yamamura/Research/check_actual_imaginary_content.py\`.
