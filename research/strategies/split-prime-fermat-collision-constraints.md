# Actual split-prime collision restrictions from Fermat quotient linear forms

Refs #1 (target/exploration; scope comment 7542675272), #151/#202/#227/#228/#230, #235–#259, concurrent #260–#274 (especially #262/#266/#268/#270/#272). Primary role: mathematical research. Prose proof candidate, not Lean-verified. We use the known finite-logarithm split-prime filter but derive simultaneous constraints on actual critical values, not a new finite range or a universal prime-selection claim.

## 1. Exact affine forms at p=2n+1

Let n>1 be odd, p=2n+1 prime, L=lcm(1,...,n), G=L F_n, and R_d=Res(Phi_d,G), d>1 dividing n. The normalized discriminant product is P=prod R_d; when n is an odd square, disc(F_n)=n L^(1-n) P and the prefactor is a square. All nth roots are in F_p, and p>n. Let l(X)=sum_{j=1}^{p-1} X^j/j over F_p and let q_p(a)=(a^(p-1)-1)/p mod p for rational p-adic units a. The latter is additive under multiplication and q_p(-1)=0.

For t in F_p*, put A(t)=F_n(t²). The even terms in l(t)+l(-t) give A(t)=1+l(t)+l(-t). For rational lifts t, t±1 units, the binomial identity l(t)=(1-t^p-(1-t)^p)/p mod p (valid also for rational p-integral lifts), gives
    A(t)=1+(t-1)q_p(t-1)-(t+1)q_p(t+1).
The formula follows by expanding a^p=a(1+p q_p(a)) modulo p² and cancelling the two t terms. This proof uses actual harmonic values and is not a support-only model.

Consequently with u=q_p(2), v=q_p(3), for p>3 the values at the four nth roots 4,9,4^(-1),9^(-1) respectively are:
    a=1-3v,
    b=1-6u,
    c=1+2u-3v/2,
    d=1-10u/3+2v.
For example q_p(4)=2u, q_p(3/2)=v-u. The same method gives a general affine linear feasibility test for simultaneous zeros at any rational t_i², by factoring the numerators and denominators of t_i±1. Specifically, if the coefficient matrix M of the Fermat quotients has a left nullvector w with w·1 nonzero modulo p, the corresponding critical values cannot all vanish: w·A=w·1. A rational nullvector can be cleared of denominators, so an inconsistent rational subsystem is inconsistent at all primes except an explicitly finite set. This applies to actual geometric roots even when the conductors differ.

Independently of rational lifts, l(t)=l(1-t) and l(1/t)=-l(t)/t in F_p, the latter by reversing the summation. The first follows from the symmetric binomial formula. Solving for l(t) from A(t) and A(1/t) gives 2l(t)=A(t)-t A(1/t)+t-1. Thus for every t not 0 or 1,
    A(t)-t A(1/t)-A(1-t)+(1-t)A(1/(1-t))=1-2t.
This excludes the simultaneous four-root collision on this additive/inversion configuration whenever t != 1/2. In contrast to a reciprocal-only restriction, the two pairs need not have the same exact conductor.

## 2. Order-three factor and exact joint obstruction

Assume 3|n, p>3. Choose a primitive sixth root t in F_p and lift it to the root of X²-X+1 in Z_p (simple root). Then 1-t=t^(-1), so l(t)=l(t^(-1))=-l(t)/t, implying l(t)=0 as t!=-1. Also (1+t)²=3t and t^n=-1 since n is odd and 3|n. Hence (1+t)^(p-1)=(-3)^n ≡1 mod p. The binomial identity at the lift gives
    l(-t)=(1+t)(1-(-3)^n)/p mod p.
Because ((-3)^n)^2=3^(p-1), the quotient in this expression is -v/2 mod p. Therefore
    F_n(t²)=1-(1+t)v/2,
    F_n(t^(-2))=1-(1+t^(-1))v/2,
    R_3/L² = 1-3v/2+3v²/4 mod p.                 (1)
Here the equality for R_3 means reduction in F_p, where L is a unit; t+t^(-1)=1. The affine relation between the two values is A(t^(-1))=t^(-1)A(t)+t. Thus they cannot both vanish, and when one vanishes the other is t or t^(-1), a nonsquare because p=2n+1 and t has even order six while the subgroup of squares has odd order n. In particular the nonsingular inverse partner contributes a negative unit character at every singular depth, without making any claim about other factors.

If F_n(4)=0, v=1/3 and (1) becomes 7/12, nonzero at p>7. Hence the actual critical zero at 4 cannot collide with ANY order-three zero at these completely split primes. Its exact conductor is ord_p(4), different from 3 for p>7 (p|4³-1 would force p=3 or 7). The unit class of R_3 is then [21]. For odd square n=s² and p prime, p>3 forces 3|s; p≡3 mod8 and p≡7 mod12. Quadratic reciprocity gives (21/p)=(p/7), so when p>7 this class is negative precisely for s²≡1 or 2 mod7. These are conditional exact constraints, not a universal negative total product.

More generally, any two vanishing members of (a,b,c,d) determine u,v uniquely (all six determinants have prime factors at most 5). The six rational solutions and the corresponding value of (1) are:
| pair | u | v | R_3/L² |
|---|---:|---:|---:|
| a,b | 1/6 | 1/3 | 7/12 |
| a,c | -1/4 | 1/3 | 7/12 |
| a,d | 1/2 | 1/3 | 7/12 |
| b,c | 1/6 | 8/9 | 7/27 |
| b,d | 1/6 | -2/9 | 37/27 |
| c,d | 7/2 | 16/3 | 43/3 |

The remaining two forms in each row are nonzero over F_p for p>43 (direct substitution: respectively (5/6,10/9), (5/2,5/2), (-2,3/2), (-5/3,20/9), (5/3,5/3), (-15,-20)). Consequently for p>43 at most two of the four roots are singular; if R_3 is singular, at most ONE of them is singular and 4 is excluded. In particular the presence of two singular roots among these four forces R_3 to be a unit with one of the exact classes [21], [21], [111], [129]. This is a simultaneous restriction on actual split-prime support and unit classes, stronger than testing the four zeros separately. It holds for every odd square of the hard quarter satisfying the stated prime hypothesis (no degree cutoff).

## 3. Strict comparison and limitations

At hard degree n=441, p=883 is prime, ord_p(4)=441 and ord_p(9)=63. The separate order and common-L fiber budget of #255 allow simultaneous support at conductors 3 and 441; they do not exclude the specific root 4 together with an order-three zero. Section 2 excludes that actual root configuration. It does not rule out collisions at OTHER roots of conductor 441. Likewise the four specified roots occupy conductors 441 and 63, all residue degrees one; the geometric count bounds of #255/#266 alone allow this small configuration. The exact arithmetic controls are a=287,b=832,c=750,d=272 and R_3/L²=485 mod 883. This is a strict refinement of necessary support-pattern conditions, not newly covered n. At p=28843, n=14421 (not square), one order-three critical value actually vanishes and its inverse partner is a nonsquare unit; the checker verifies this independently by direct Horner evaluation.

#255 constructs abstract split support assignments with p≡1 mod n. Our constraints remove particular assignments of geometric zeros at the subclass p=2n+1; they do NOT exclude that abstract model as a whole. #262/#268/#270 use actual cross-indices or coefficient content, which can apply at more primes; the distinct delta here is a closed-form affine constraint and order-three unit formula with no actual large resultant evaluation. #272's cross-prime conditions and #273/#274's GRH conditions do not supply a pointwise existence theorem for this subclass. Even p=2n+1 need not be prime, and the displayed affine constraints do not determine the product of all critical values. If the global discriminant is square, the odd-depth roots must still cancel in parity and their units must multiply to a square; we cannot prove these requirements incompatible. No claim of a complete proof or a stronger bound than #228/#263 on exceptional degrees.

## Verification and handoff

Exact local Python 3 checker passed: six rational pair certificates, 44 small-prime controls, two hard-square controls (441 and 56169), and one order-three singular control. Direct Horner evaluations use modular inverses; no full integer resultant was computed. The rational proof is independent of these tests. Replay `python3 Yamamura/Research/check_split_fermat_constraints.py`. Lean 4.36.0 now contains `Yamamura.Research.SplitPrimeFermatConstraints`: kernel-reduced exact rational pair-certificate arithmetic, hard-square prime/root power certificates, affine control residues, hard-quarter scale, and replay dimensions. The finite-log binomial/even-term identity, actual norm formula, affine system, order-three norm identity, and exact left-null obstruction remain unformalized. Local verification: PASS exact Python checker (six rational pair certificates, 44 small-prime controls, two hard-square controls, one order-three singular control); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). Target/Result/graph/route unchanged. First formal obligation: finite-log binomial formula and even-term filter, then the affine forms, order-three norm and exact pair certificates. Next:
    python3 Yamamura/Research/check_split_fermat_constraints.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
Remaining mathematical goal: find a degree-dependent prime for each hard square at which the full norm product is nonsquare, or prove a contradiction across actual support and unit patterns at all primes. This note only removes specific collision configurations.
