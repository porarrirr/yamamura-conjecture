# Dyadic square class of the truncated logarithmic discriminant

Refs #1 (target; exploration, mathematical research). Complementary to PR #2.
Verification: the mod-8 principal-minor expansion and its sparse cyclic
zero-diagonal form are now Lean-verified. The exact opposite-pair count,
resultant/CRT identity, coefficient reduction, and finite-field arguments
remain mathematical proof candidates. No selected route is asserted.

## Claim

For odd n >= 9 with n = 1 mod 4, write a=2^e <= n < 2a, b=a/4.
Put A=a F_n in Z_(2)[X], G_n=1+X+...+X^(n-1), R=Res(G_n,A).
Then R is odd, and the odd 2-adic square-class representative
D=n R satisfies

| range | R mod 8 | D mod 8 |
|---|---:|---:|
| 4b <= n < 5b | 3 | 3n |
| 5b <= n < 6b | 7 | 7n |
| 6b <= n < 7b | 1 | n |
| 7b <= n < 8b | 5 | 5n |

Here residues are taken in Z_(2)/8 = Z/8. As F_n'=G_n and
lc(F_n)=1/n, disc(F_n)=n a^(-(n-1)) R for n=1 mod 4
(Cullinan–Gajek-Leonard 2025, Eq. (2), or the resultant formula).
Since n-1 is even, a^(-(n-1)) is a rational square.
An odd rational square in Z_(2) is 1 mod 8. Thus D != 1 mod 8
proves the desired nonsquareness, and hence the conjecture for this n
conditional on the published alternating-group containment.

## Proof

Work over S=Z/8. Since n>=9, e>=3 and a=0 in S.
Only coefficients with indices k divisible by b can survive reduction
of a/k; for k=jb (1<=j<=7) the coefficients are respectively
4,2,4,1,4,6,4, stopping at floor(n/b). The constant coefficient
vanishes. These values are obtained by cancelling powers of two
before inverting the odd denominator. In particular A=X^a mod 2.

In the cyclic algebra C=S[X]/(X^n-1), X is a unit. Write
X^(-a) A = U=1+2V+4W with
V=X^(-2b) + 3 I(n>=6b) X^(2b),
W=X^(-3b)+X^(-b)+I(n>=5b) X^b+I(n>=7b) X^(3b).
Here I is 0 or 1. In the cyclic basis 1,X,...,X^(n-1) multiplication
by X^j is a cyclic shift. All listed shifts are nonzero mod n.
The determinant of multiplication by U is therefore 1 mod 8 unless
both shifts in V occur, in which case it is 1-4*3*n=5 mod 8.
The abstract matrix part of this expansion is kernel-checked in Lean 4.36:
`Yamamura.Research.Mod8DeterminantExpansion` proves the zero-diagonal
quadratic coefficient, and `Yamamura.Research.CyclicShift` proves that a
cyclic matrix with zero zero-shift coefficient satisfies the same sparse
mod-8 expansion. It also proves zero trace/diagonal entries for nonzero
cyclic shifts and determinant +1 for the one-step shift at odd length.
Indeed, in the Leibniz expansion, any term with at least three
off-diagonal entries vanishes mod 8; one off-diagonal entry cannot
occur; two can contribute only as a transposition of opposite
shifts from 2V. Two shifts of the same sign cannot cancel because
0<4b<n. When both opposite shifts occur there are exactly n distinct
unordered pairs {i,i+2b} mod n (n is odd and 4b is not 0 mod n).
Each contributes -12. All diagonal entries equal 1.
The shift X^a has determinant +1 because a cyclic shift on odd n
positions is even.

Since G_n(1)=n is a unit in S, the ideals (X-1),(G_n) are comaximal,
and C splits as S x S[X]/(G_n). Multiplication by A has determinant
A(1) R (the monic resultant is the multiplication determinant).
The four values of A(1)=U(1) mod 8 are 3,7,5,1 respectively,
all units. Dividing the cyclic determinant 1,1,5,5 by these
values gives R=3,7,1,5 mod 8 as claimed. This also establishes
that R is odd; no separability assumption in characteristic 2 is
needed for this determinant argument.

## Consequences

For all n=1 mod 4 in the first two ranges, D is 3 or 7 mod 8.
In the third range n=5 mod 8 suffices; in the fourth n=1 mod 8
suffices. In particular, for odd square n>=9, the only range not
settled by this dyadic test is 6b<=n<7b, because every odd square
is 1 mod 8.

An infinite square-degree family covered is n=(2^k+1)^2, k>=4:
a=2^(2k) and 1<n/a<5/4. An infinite square-degree family not
covered is n=(5*2^(k-2)+1)^2, k>=4:
3/2<n/2^(2k)<7/4. For these latter n, D=1 mod 8 and the
discriminant is a square in Q_2 by the standard odd-unit criterion.
This is not a global counterexample.

## Reproduction

Python 3.13.5: from repository root run
```sh
python3 Yamamura/Research/dyadic_square_class.py
```
31 independent quotient-matrix determinants (n=9,13,...,129)
match the formula. Formula enumeration for n=9,13,...,999997:
249999 degrees, residues {1:59464,3:65537,5:59464,7:65534}.
Of 499 odd squares (9 through 998001), 378 are witnessed and 121
remain. This is an enumeration of the proved candidate formula,
not independent determinant checks for all one million degrees.

## Remaining obligations and handoff

No claim of literature priority. The sparse cyclic zero-diagonal determinant
expansion, cyclic-shift trace/diagonal facts, and odd-length cyclic-shift
determinant sign have been formalized in Lean 4.36. The remaining formal
obligations are the monic multiplication determinant/resultant identity,
CRT splitting, coefficient reduction, and the exact opposite-pair count
showing that the determinant is 1 if t=0 and 5 if t=1 for the stated sparse
V and W. Then connect to disc(F_n). Repository test and verifier results
are recorded in the PR. The fixed target is unchanged and no active route
has yet been agreed. See the separate fixed-prime obstruction note.
