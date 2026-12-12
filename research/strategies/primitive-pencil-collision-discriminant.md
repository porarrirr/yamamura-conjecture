# One all-conductor discriminant bounds primitive cancellation

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7565340817)),
#478/#479/#482/#484. Mathematical research, exploration.
This transfers the dyadic separation in #484 to a single
**unoriented** primitive characteristic polynomial; it does
not require a common imaginary quadratic subfield shared by
the conductors. It gives a prime power and composite
collision budget and an exact dyadic discriminant. Section 3
removes the odd real residue degree restriction on separability.

## 1. Primitive poles and their collision budget

Let \(n>1\) be odd, \(N=(n-1)/2\), \(m=(n+1)/2\),
\(A=LF_n\), \(B=X^{n+1}A(X^{-1})\). Use
\(P=X^{-m}(A+B),\ UD=X^{-m}(B-A)\),
\(Y=X+X^{-1}, U=X-X^{-1}\), as in #478. The trace
polynomial \(Q\) of \(\Psi_n\) has degree \(N\).
Reverse the primitive pencil from #479; equivalently, take
the primitive part \(\mathcal E_0(T)\) of
\[
 \mathcal E(T)=\operatorname{Res}_Y\bigl(Q(Y),T P(Y)^2-(Y^2-4)D(Y)^2\bigr).
\]
At a trace \(y=z+z^{-1}\), let \(r(z)=B(z)/A(z)\). The
projective root in the new parameter is
\[
       \theta_y=\frac{(y^2-4)D(y)^2}{P(y)^2}
                =\left(\frac{r(z)-1}{r(z)+1}\right)^2 ,
\]
with the usual infinity when \(P=0\). This is independent
of the choice of \(z\) or its inverse.

At every odd \(p\nmid n\) work in an unramified splitting
field for \(Q\). For each trace prime divide the corresponding
linear factor by \(p^{2r_y}\) where
\(r_y=\min(v(P(y)),v(D(y)))\); \(y^2-4\) is a unit, so by
Gauss content the product is primitive up to a scalar unit.
If a trace carries positive primitive depth \(k_y>0\),
both normalized entries are units, the affine root \(\theta_y\)
is defined, and \(v_p(\theta_y-1)=k_y\) exactly. Distinct such
geometric roots with depths \(k_y,k_w\) have determinant wedge
of valuation at least \(\min(k_y,k_w)\). Thus
\[
 v_p(\operatorname{Disc}(\mathcal E_0))
       \ \ge\ 2\sum_{y<w:\ k_y,k_w>0}\min(k_y,k_w).
\]
This counts all geometric embeddings, so within a degree-\(f\)
orbit all \(f\) active places appear; between two orbits the
pair count is the product of residue degrees. The determinant
wedge formula is valid even if some *inactive* factors have
nonunit affine leading coefficient. It is the usual product
of squared pair differences after cancelling leading factors.
At \(p\) with discriminant valuation at most one, any active
trace is therefore the only one, is linear, and its depth
parity survives in the whole primitive rational product.

For any conductor cut \(S\sqcup T\), let \(B_{0,S},B_{0,T}\)
be the respective primitive factors of the original pencil
in #479. Then, away \(n\), any rational odd-valuation prime
of \(B_{0,S}(1)\) that cancels across the cut must divide
\(\operatorname{Res}(B_{0,S},B_{0,T})\), since both primitive
factors have a root at 1 modulo that prime.
The reciprocal transformation preserves their resultants
up to signs, with the same statement in \(\mathcal E_0\).
Consequently the part of \(B_{0,S}(1)\) prime to \(n\) and
to this crossing resultant must be a square under the
global square hypothesis. This is a factorization-free
divisibility criterion, by iterated gcd removal. A proof that
the crossing resultant never vanishes is supplied next in a
large range, rather than assumed for the criterion.

## 2. Exact dyadic discriminant when traces separate

Suppose now \(n\) is in Q3. Put
\(M=2^{\lfloor\log_2 n\rfloor},\ d_0=\gcd(n,2M-1)\),
\(k=(d_0-1)/2\). Assume either \(d_0=1\), or the order of 2
in \((\mathbb Z/n)^\times/\{\pm1\}\) is odd (equivalently
the real cyclotomic field has odd residue degree at 2).
The second condition holds in particular for \(n=q^{2a}\)
with \(q\equiv3\bmod4\), and also for composite degrees
with all prime divisors \(q\equiv3\bmod4\) and a common
value of \((2/q)\). The first applies to any \(n\), regardless
of its 2-residue degree.

Write \(w=z^{M/4}\), \(\tau=w+w^{-1}\). The same direct
coefficient identity as #484 is
\[
 r(z)\equiv z^{1-2M}\left[1+4(w^2+w^{-2}+w^3+w^{-3})\right]\pmod8 .
\]
The digit is \((\bar\tau+1)^3+1\) over the real residue field.
Reduction of odd torsion is injective. If \(d_0=1\), the
leading powers already separate all the nonidentity roots.
Otherwise cubing is injective on the odd real residue field.
In either case no \(r(z)\) is \(1\) or \(-1\): if its leading
power is 1, its digit is nonzero from \(\bar\tau\ne0\),
so it is 1 mod 4 but not mod 8. In particular \(P,D\) are
both nonzero at all trace roots. For distinct traces \(y_i,y_j\),
neither \(r_i=r_j\) nor \(r_i r_j=1\) is possible. For
equality, the corresponding quotient of leading powers must
first agree exactly, since it is odd torsion. The mod-8
comparison then separates the unequal cubic digits. This
proves \(\mathcal E_0\) (and \(B_0\)) are separable, so the
crossing resultants of disjoint conductor cuts are nonzero.

More precisely, \(v_2(r_i-r_j)\) is 0 or 2 according as
\(z_i/z_j\) does not or does lie in \(\mu_{d_0}\);
\(v_2(r_i r_j-1)\) has the same dichotomy for \(z_i z_j\).
Put \(\ell_i=1\) if \(z_i\in\mu_{d_0}\), otherwise 0.
Then \(v_2(r_i+1)=\ell_i\). The leading coefficient of
the normalized factor of \(\mathcal E_0\) at that trace is
a unit, since \(v_2(P_i)=\ell_i\) is the jet minimum.
The exact difference identity is
\[
 \theta_i-\theta_j
 = \frac{4(r_i-r_j)(r_i r_j-1)}
         {(r_i+1)^2(r_j+1)^2}.
\]
Among the unordered pairs of distinct real traces, the
two indicators \(z_i/z_j\in\mu_{d_0}\) and
\(z_i z_j\in\mu_{d_0}\) count \(2\binom{k}{2}\) from the
identity coset and \(\frac{n/d_0-1}{2}\binom{d_0}{2}\) from
the inverse-paired nonidentity cosets (each contributes one
indicator for each pair of its \(d_0\) traces). The exact
discriminant valuation is therefore
\[
 \boxed{\ v_2(\operatorname{Disc}(\mathcal E_0))=
 4\left[\binom{N}{2}+2\binom{k}{2}
       +\frac{n/d_0-1}{2}\binom{d_0}{2}-k(N-1)\right].\ }
\]
This also gives the exact forced dyadic factor of
\(\operatorname{Disc}(B_0)\) by reciprocal reversal. Unlike
the oriented index of #484, this counts **any** two
primitive active trace places, including across distinct
constituent quadratic fields in a composite degree.

## 3. Separation modulo 32 throughout Q3

**The extra hypothesis in §2 is not necessary for separability.**
For every odd Q3 degree the reciprocal-ratio values \(r(z)\)
on the nonidentity \(n\)-th roots are pairwise distinct, and
no value is \(1\) or \(-1\). Thus **all** cutting
resultants of §1 are nonzero throughout Q3, including when
the real 2-residue degree is even and \(d_0>1\). The closed
valuation formula of §2 is still for its stated range:
outside that range compatible pairs can separate later.

The low stages \(M<32\) can use §2 with \(d_0=1\) (the relevant
odd Q3 degrees there are 13, 25 and 27). Otherwise put
\(t=z^{M/8}\), \(b=\mathbf1_{\{n\ge13M/8\}}\), and let
\(T_j=t^j+t^{-j}\). The mod-16 coefficient expansion of the
actual \(A(z)/((L/M)z^M)\) uses indices \(jM/8\) for
\(1\le j\le12+b\), with coefficients \(8/j\) after cancelling
their powers of 2. Subtracting that expansion at \(t\) from
the one at \(t^{-1}\), then dividing by the former, gives
\[
 r(z)/z^{1-2M}\equiv1+4F+8G\pmod{16},\quad
 F=t^6-t^{-6}+t^{-4}-t^4,\qquad
 \bar G=T_7+T_{10}+T_8+(1-b)T_5\pmod2 .
\]
For example the missing \(j=13\) term changes exactly the
\(T_5\) digit.

For an integral element \(W=[a]+2[b_1]\bmod4\) in an
unramified ring, the second Teichmüller digit satisfies
\(b_1^2=(\sigma W-W^2)/2\bmod2\), where \(\sigma\) is Frobenius.
Apply this to \(W=F+2G\). The first digit is
\((\tau^3+\tau^2+\tau)^2\) for \(\tau=\bar t+\bar t^{-1}\).
For \(F\) the square of the second digit is
\(t^{-12}+t^8+T_2+T_{10}\) modulo 2: the two negative
terms supply the first two squares and the cross terms
supply the remaining trace terms. Taking the square root
and adding \(\bar G\) gives the second digit
\[
                   K(t)=t^{-6}+t^4+T_1+T_7+T_8+T_{10}+bT_5
                   \pmod2 .
\]
Reduction by \(t^2+\tau t+1\) expresses this as
\(a(\tau)t+b_1(\tau)\), where
\[
 a(z)=z^5+z^3+z,\qquad
 b_1(z)=z^{10}+z^8+z^7+z^4+
        \begin{cases}z^5,&b=0,\\z^3+z,&b=1.\end{cases}
\]
If \(r(z)=1\), reduction first forces the root-of-unity
leading term to be exactly 1. The first digit would imply
\(\tau\in\{0,\omega,\omega^2\}\) where \(\omega^2+\omega+1=0\).
The trace 0 is the excluded identity; for the other two
both quadratic roots have \(K(t)=\tau\ne0\), checked in
\(\mathbb F_{16}\) by the certificate. The value \(-1\)
is already excluded modulo 4 when the leading term is 1.

For two distinct traces equal at the first digit, interchange
the pair if needed so that \(\tau'+1=\omega(\tau+1)\).
Second-digit equality now implies a common root of two
monic quadratics for \(K\), since \(t^2+\tau t+1=0\):
\[
 K^2+A(\tau)K+B(\tau)=0,\qquad
 A(z)=za(z),\quad B(z)=b_1(z)^2+za(z)b_1(z)+a(z)^2 .
\]
With \(E=A(\tau)+A(\tau')\), \(F=B(\tau)+B(\tau')\),
elimination gives \(F^2+A(\tau)EF+B(\tau)E^2=0\).
This polynomial has degree 40 over \(\mathbb F_4\)
in both profiles. The verifier checks its factors and
irreducibility, enumerates all roots of each degree-\(d\)
factor and both of their quadratic lifts over
\(\mathbb F_{2^{4d}}\), and checks the \(K\) equality.
The linear factor \(\tau=1\) has equal traces and makes
no distinct pair. Other factor degrees are 7,11 for
\(b=0\), and 2,2,15 for \(b=1\). There are respectively
36 and 38 distinct-trace pairs passing the mod-16 test.

For each of these pairs take exact Teichmüller lifts modulo
32 in the monic integral lift of the finite-field modulus,
verifying their reductions and odd-order powers. Its mod-32
evaluation variable is the square root of the previous
\(t\), i.e. \(z^{M/16}\). The full coefficient template has
the coefficients \(16/j\) with 2-parts cancelled, at powers
\(j-16\) for \(1\le j\le K\). Here \(K=24,25\) for
\(b=0\), \(K=26,27\) for \(b=1\). Both admissible
subprofiles separate **all** the candidate pairs modulo 32.
The test is finite independent of degree, because the two
eliminant polynomials and four coefficient templates exhaust
the possibilities. Equality of ratios first forces the
leading root-of-unity factors to match exactly (odd torsion
reduces injectively), so no extra leading constants enter
the comparisons. The case \(r(z)r(w)=1\) reduces to comparing
\(r(z)\) with \(r(w^{-1})\). This proves the separability
claim throughout Q3.

The active leading indicators of §2 now have pair valuations
between 2 and 4, while an inactive indicator still gives 0.
With \(C=2\binom{k}{2}+\frac{n/d_0-1}{2}\binom{d_0}{2}\),
\[
 4[\binom N2+C-k(N-1)]\le v_2(\operatorname{Disc}(\mathcal E_0))
 \le 4[\binom N2+2C-k(N-1)].
\]
The necessary distinction here is high dyadic precision
of a *collision index*, not an odd-prime sign proof.

## Verification and missing step

Replay `python3 Yamamura/Research/check_primitive_pencil_collision_discriminant.py`
(python-flint 0.9.0, SymPy 1.14.0). Exact dyadic Laurent
coefficient and coset checks include actual composite Q3
degrees \(3249\) and \(25921\) with odd real residue degree,
and \(25,105\) with even real degree but \(d_0=1\).
The finite separator is replayed by python3 Yamamura/Research/check_q3_dyadic_separation32.py.
It also evaluates every ratio directly modulo 32 at actual
49, 195 and 441; the latter two have even real residue degree
and nontrivial leading cosets.
Direct integer pencil discriminants test \(25,27,49,99,105\);
at \(49\) the forced exponent is 1104. A synthetic
nonharmonic perturbation at \(49\), retaining all actual
coefficients modulo 8, prescribes two positive-depth
primitive trace sectors at \(491\); the resulting
\(B_0(1)\) has depth 2 and the primitive discriminant
records the collision. This does not assert a collision for
the actual \(F_{49}\). Lean checks the cross wedge identity
and the finite degree-count algebra, not the field argument.

This gives one global primitive collision budget and a
cut criterion without imaginary-field labels. It does not
bound the odd square part of the actual collision discriminant,
force a cut with the needed odd support.

## Lean verification status

`Yamamura.Research.PrimitivePencilCollisionDiscriminant` compiles under Lean 4.36 and is kernel-checked: primitive pair wedge `((x−1)(y+1))²−((y−1)(x+1))² = 4(x−y)(xy−1)` — the cross trace-ratio discriminant input, same-target wedge, valuation budget, and quadratic eliminant annihilation for the mod-32 certificate. Registered as graph node `primitive-pencil-collision-discriminant-input`. Field proofs, exact dyadic discriminant exponents, and squareclass exclusion remain unformalized.
