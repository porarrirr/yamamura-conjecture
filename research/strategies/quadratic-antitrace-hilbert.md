# A rational anti-trace probe detects real nonsquares, including inert places

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7657773992),
exploration at the fixed target. Compares the global absolute
word of [#834](https://github.com/porarrirr/yamamura-conjecture/pull/834)
with the quadratic orientation moment of
[#838](https://github.com/porarrirr/yamamura-conjecture/pull/838).
The new probe is a rational number. Its exact odd-place law includes
an **inert contribution** invisible to the odd-residue-degree jet,
and its conductor-swapped difference isolates split companions.
It does not assert a nonzero seed at every degree.

## A rational symbol, and the split and inert formulas

Let \(q\) be any odd prime, \(n=q^{2r}\) an actual strict-Q3 degree,
\(A=L_nF_n\), and
\[
 K_j=\mathbf Q(\zeta_{q^j}),\quad
 k=\mathbf Q(t),\quad t^2=d=(-1)^{(q-1)/2}q,\qquad
 B_j=N_{K_j/k}(A(\zeta_{q^j})).
\]
Choose compatible embeddings of the unique quadratic subfield
\(k\) in the packets. Set \(C=\prod_j B_j\),
\(D=N_{k/\mathbf Q}(C)\), and
\[
                    R_C=-t(C-\bar C)\in\mathbf Q.
\]
The same formulas apply to a \(C\) obtained by conjugating an
arbitrary selection of the \(B_j\), since its norm is still \(D\).
The exact critical resultant \(D\) has the discriminant
squareclass. It is nonzero and positive (pair inverse critical
roots); the square factor follows from the derivative formula
as in [Cullinan–Gajek-Leonard](https://math.colgate.edu/~integers/z39/z39.pdf).
If \(R_C=0\), then \(C\) is rational and \(D\) already is a rational
square; define this probe to be identically trivial in that case.
Otherwise put \(\Psi_p(C)=(D,R_C)_p\), a sign. We use the tame formula,
the Steinberg identity, and the product formula for the quadratic
Hilbert symbol, in [Serre, *A Course in Arithmetic*, Chapters III–IV](https://link.springer.com/book/10.1007/978-1-4684-9884-4).

* **Split \(p\ne2,q\).** Write \(C_1,C_2\) for the two values
  in \(\mathbf Q_p\), with \(t_p\) the image of \(t\) at the first.
  Then
  \[
     \Psi_p(C)=(D,-t_p C_1)_p
       =(C_1,C_2)_p(C_1,t_p)_p(C_2,-t_p)_p .
  \]
  For the first equality, the quotient of the probes
  \((-t_p C_1)/(-t_p(C_1-C_2))\) equals
  \((1-D/C_1^2)^{-1}\). It has trivial symbol against \(D\)
  by Steinberg. The second equality follows by bilinearity and
  \((x,x)_p=(x,-1)_p\). In bits, put \(a,b\) for the two depth
  parities, \(u,v\) for the normalized unit bits,
  \(\delta=\chi_p(-1)\), \(\kappa=\chi_p(t_p)\). The resulting
  bit is
  \[
       (u+v+\delta(a+b))b+(a+b)(v+\kappa).
  \]
  This recovers the form of the square-blind orientation formula
  at odd residue degree **without** a Taylor projection or the
  assumption \(q\equiv1\bmod4\). It is invariant under swapping both
  the labels and the chosen square root \(t_p\).

* **Inert \(p\ne2,q\).** Write \(e=v_{k_p}(C)\) so that
  \(v_p(D)=2e\), and put \(u=\chi_p(D/p^{2e})\) for the unit bit.
  Then the \(\Psi_p(C)\)-bit is exactly \(e u\).
  In fact let \(c=C/p^e\). If \(u=1\), then
  \(\bar c\bmod p\ne c\bmod p\): otherwise the residue is in
  \(\mathbf F_p\), its norm is its square, and \(u=0\).
  Thus \(v_p(R_C)=e\), and the tame rational symbol gives \(e u\).
  If \(u=0\) it is trivial because \(D\) is locally square.
  This can genuinely detect a **nonsquare angular unit at even
  rational valuation**, not an odd valuation in disguise.

* **Support and parity.** A locally square place has \(\Psi=+1\)
  automatically. With no stationary contact at an odd \(p\ne q\),
  \(D\) is a unit; if \(p\mid R_C\), the two residues of \(C\)
  agree, so \(D\bmod p\) is their square in \(\mathbf F_p\).
  If \(p\nmid R_C\), both arguments are units and the symbol is
  already trivial. Thus the support lies inside the stationary
  primes, even though not all nonsquare stationary places are
  seen. At \(2\), strict Q3 gives \(D\equiv1\bmod8\) as in #693.
  At \(q\), \(q^{2r}F_n\) reduces to 1 at every place above \(q\)
  on the critical torsion; each local norm of the normalized
  weight is \(1\bmod q\). Returning to \(A\) multiplies the rational
  norm by a square (the common scalar is raised to \(n-1\)).
  Thus \(D\) is square at \(q\) as well. It is positive at infinity.
  The rational product formula therefore gives
  \[
         \boxed{\ \prod_{p\ne2,q,\ p\ {\rm finite}}\Psi_p(C)=+1.\ }
  \]
  In particular, an odd census of negative bits forces a **different
  rational nonsquare place**. Arbitrarily many locally square
  colliders cannot absorb that deficit.

For orientation, at every \(p\ne2,q\) the bit above is also the sum
of the Hasse bit of \(\operatorname{Tr}_{k/\mathbf Q}(C x^2)\)
and the two (or one) Gauss bits \((C,t)_P\) over \(p\) in \(k\).
At split places this is the displayed identity. At inert places
the rank-two form is \(p^e\) times a unimodular form with determinant
squareclass \(dD/p^{2e}\), so its Hasse bit is
\(e(\delta+1+u)\). The residue norm of \(t\) is \(-d\), giving
the Gauss bit \(e(\delta+1)\). Their difference is \(eu\).
When \(q\equiv3\bmod4\), the odd-order average of #834 is exactly
the Gauss bit for **unswapped** \(C\): the product of \(1-\zeta_q^a\)
over quadratic-residue exponents \(a\) is \(t\) up to choice of sign
(and an odd torsion square for \(q=3\)). For \(q>3\), the sum of
these exponents is zero modulo \(q\); inversion exchanges the
two products and negates them, while their product is \(q\).
Each pushdown has odd relative residue degree, so summing over
the fibres gives the norm to \(k\) used here. This explains
why the rational probe can keep the inert channel missed by an
odd-degree jet. The rational product formula itself holds for both
classes of \(q\bmod4\) and all choices of conjugation.

## The conductor swap removes the inert channel exactly

For \(n=q^2\) write \(L=B_1\), \(U=B_2\), and \(C_+=LU\),
\(C_-=L\bar U\). Both norms equal \(D\).
At inert \(p\), conjugating \(U\) changes neither the valuation
of \(C\) nor the norm unit, so
\(\Psi_p(C_+)\Psi_p(C_-)=+1\). At a split prime, if the residue
degree \(f=\operatorname{ord}_q(p)\) of \(K_1\) is even, each branch
valuation is a multiple of that even \(f\) (residue degrees in
higher packets are multiples of \(f\)). If the two valuations are
unequal, the valuation of \(R_C\) is their even minimum. If
they are equal, either the two leading residues agree, making
\(D\) locally square, or \(R_C\) again has the even minimum.
Thus both probes are trivial there too. At an inert prime their
common individual bit also vanishes when \(v_2(q-1)>1\), since
the relative residue degree over \(k\) is then even throughout
the packets. Consequently the product probe has nontrivial bits
**only at split primes of odd \(f\)**, and only when the full
rational discriminant is nonsquare there.

At a split prime with **one geometric contact of odd depth**,
the product bit has especially simple rational data:
\[
 \Psi_p(C_+)\Psi_p(C_-)=
 \begin{cases}
  \displaystyle\left(\frac{N_k(U)}p\right)&\text{lower contact},\\[4pt]
  \displaystyle\left(\frac{-N_k(L)}p\right)&\text{upper contact}.
 \end{cases}
\]
For a lower contact the nonvanishing branch of \(L\) is the same
in both products; the quotient of the two probe residues is the
quotient of the two upper residues, of quadratic class \(N_k(U)\).
For an upper contact the surviving branch switches, so that
quotient has quadratic class \(-N_k(L)\). The probe is a unit at
these primes and \(v_p(D)\) is odd, so these classes give the symbol
directly. The signs do not depend on the arbitrary orientation.

## An integer compression of the signed obstruction

Write \(C=(X+Yt)/2\), with \(X,Y\in\mathbf Z\), and put
\(g=\gcd(X,Y)>0\), \(X_0=X/g\), \(Y_0=Y/g\).
The two rational squareclasses in the probe can thus be represented by
\[
    D_0=X_0^2-dY_0^2,\qquad R_0=-d gY_0 .
\]
At every odd \(p\ne q\) outside the support of \(g\), a prime
dividing \(D_0\) is prime to \(Y_0\), so it is split in \(k\) and
the local symbol is simply
\(\left(\frac{-d gY_0}{p}\right)^{v_p(D_0)}\).
If \(p\nmid D_0\) but \(p\mid Y_0\), the first argument is a square
unit and the symbol is trivial. Consequently the product on any
cofactor of \(D_0\) coprime to \(2qg\), keeping full prime powers,
is a Jacobi symbol with numerator \(R_0\); its contributing primes
need not be individually factored. The inert defects all lie in
the integer content \(g\). This is a computational compression,
not an exclusion of the split support or a claim that \(g=1\).

## Fixed-degree consequences

**A private \(p>10^6\) at \(79^2\), with an opposite-packet
character.** The exact complete collision exclusion of
[#787](https://github.com/porarrirr/yamamura-conjecture/pull/787)
gives at most one geometric contact at every rational prime.
Every contact prime then splits at least at the lower conductor;
every upper contact prime is \(1\bmod6241\). Using this previous
exact gcd certificate, the replay needs only census \(p\equiv1\bmod79\).
Among the 1,029 such primes through \(10^6\), the full gcd with
the stationary polynomial is nonconstant only at 317 and
137303, with one contact each, direct lifted depth one. The
probe residues \((R_{C_+},R_{C_-})\) are \((192,196)\) at
317 and \((102122,49402)\) at 137303, with symbol pairs
\((-,+)\) and \((+,+)\), respectively, for the normalized
weights in the replay. Reciprocity for the product probe forces
another prime above \(10^6\) of **odd rational valuation**.
If it is lower, \(N_k(U)\) must be a nonresidue there; if it
is upper, \(-N_k(L)\) must be a nonresidue there. The prime is
unidentified. Independence is from the two identified primes,
not from all earlier unknown cofactors at this same degree.
The opposite-packet character is new information and the
full collision gcd is a dependency, not rebuilt by this replay.

### Signed packet separation above \(10^{10}\) at \(79^2\)

The optional exact replay strengthens the cutoff and actually fixes
a packet for the signed residual. Write \(W_L=N_k(L)\),
\(W_U=N_k(U)\). Compute both quadratic period coefficients in the
basis \(1,\eta\), where \(\eta^2=-\eta-20\) and \(t=2\eta+1\).
For \(C=a+b\eta\), its probe is \(79b\). The lower and upper norm
bit sizes are 701,806 and 55,442,837, the known two jets being
unnecessary for this calculation. With \(M_L=W_L/317\) and
\(M_U=W_U/137303\), the exact Jacobi products are:

| Remaining isolated packet | \(R_{C_+}\) | \(R_{C_-}\) | Swapped product |
| --- | ---: | ---: | ---: |
| Lower | \(+1\) | \(-1\) | \(-1=(W_U/M_L)\) |
| Upper | \(+1\) | \(+1\) | \(+1=(-W_L/M_U)\) |

The swapped deficit therefore actually remains in the **lower**
packet: some prime dividing \(M_L\) occurs oddly and has
\((W_U/p)=-1\). Independently, \(M_U\) is nonsquare. The count
of all primes in the complete splitting progressions through
\(10^{10}\) is 5,835,367 for the lower packet and 73,916 for the
upper; each remaining cofactor is coprime to its entire progression
product. This proves **two distinct private odd-valuation primes
above \(10^{10}\)**, one in each packet, with the stated nonresidue
tag on the lower one. They may coincide with earlier unidentified
witnesses at this degree. The assertion that these progressions
cover all primes in the cofactors still uses the exact #787 cut.

Optional replay: `python3 Yamamura/Research/check_q79_antitrace_packet_cofactors.py`.
Set `YAMAMURA_JET_BLOCK_BYTES=125829120` as in #787. Put the exact
[relative-channel helper](https://github.com/porarrirr/yamamura-conjecture/blob/ff88c4d61935246ae023278fcbeb65d603c02b2c/Yamamura/Research/check_q79_relative_base.py)
and the [degree-six period helper of #787](https://github.com/porarrirr/yamamura-conjecture/blob/b75c5d0d487192674bed845758d3aaa7ff8ccc78/Yamamura/Research/check_q79_period_compression.py)
on `PYTHONPATH`. The script rebuilds the upper relative constant
or accepts its exact coefficient list as a one-integer-per-line
cache. It checks both full-norm SHA-256 digests, the exact packet
coprimality, depth-one removals of the identified primes, Jacobi
symbols and the complete progression products. The lower and
upper norm digests are
`d112af1865162bfffefc906aadb9dd792816fb1f662c6021b2dcdec165e8a3a9`
and
`93d5eb992d73244ac18b808ba447be8c405a8a94abb4f36d0b12d8697a680304`.
This optional integer work and its range are not Lean proofs.

**The inert contribution is actual at \(3^{54}\).** At \(p=11\),
inert in \(k=\mathbf Q(\zeta_3)\), the sole geometric contact
factor is \(X^2+X+1\) (two roots), with divided digit \(4+6X\)
in that residue field. The angular norm is 6 and regular norm
is 1. Thus \(v_p(D)=2\), normalized unit 6 is nonsquare, and
the actual \(\Psi_{11}\) is negative. This is not an odd
valuation. A complete exact census through 2000 of odd primes
other than 3 has only five stationary primes:
\[
 p=11,\ 163,\ 433,\ 487,\ 1459,\qquad
  \Psi_p=-,\ +,\ +,\ +,\ - .
\]
In particular the first four force another rational nonsquare
past 1400 without using the last row. The replay identifies
1459 as one such companion, with a split singleton of depth
one. For checking the split rows without materializing \(3^{54}\),
use the two branch polynomials \(X^{3^{j-1}}-\zeta_3^{\pm1}\)
and compute the regular quotient modulo the short harmonic
polynomial by retaining one extra factor of the cut polynomial.
The resulting split valuation vectors and unit pairs appear
verbatim in the replay. There is no assertion that these five
primes exhaust stationary support at this degree.

**Real quadratic control at \(157^2\).** The exact singleton
checks at \(23066441\) and \(237266251\) of
[#835](https://github.com/porarrirr/yamamura-conjecture/pull/835)
give the new probe pairs \((-,-)\) and \((+,-)\), respectively.
Thus the conductor-swapped product is negative on just one
of these two places. By the independent no-contact census
through degree in #835, at least one different \(p>157^2\)
in the odd Frobenius sector has a negative swapped symbol
and is a rational nonsquare place. Unlike the \(79^2\) argument,
this control does not have an all-prime collision exclusion:
the new prime need not have odd valuation, and may coincide
with an earlier unidentified witness.

## Audit and remaining obligation

Run `python3 Yamamura/Research/check_quadratic_antitrace_hilbert.py`
with Python-FLINT, or use `--bound 150000` for a short census.
The actual symbol computations and lower/upper character checks
are exact. The Lean module checks the split and inert bit
identities, square invisibility and finite character certificates.
Number-field norms, Steinberg and rational reciprocity are
written arguments, not claimed as Lean formalizations.

This probe cannot produce a seed from a collection of locally
square places alone. To turn it into a uniform proof for a
prescribed degree, one still needs a nonzero residual or a
different obstruction valid when every collider is square and
both old signs hold. It does show that such colliders cannot
pay for this particular signed deficit, regardless of their
number, opposite orientations or mixed conductors. Fixed target,
graph and verifier are unchanged.
