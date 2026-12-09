# A joint real/imaginary collision cut at conductor 127

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7566728626)),
#465/#471/#472/#476/#484/#486/#490. Mathematical research, target/exploration.
The new data are the repeated Fourier factor in the joint field
and a second, independent ordinary-unit probe. The result is
an exact restriction on the actual single paired-prime case,
not a general exclusion of multiple paired-prime contributions.

## 1. Reciprocity before projecting either set of labels

Let \(q=127\), \(E\subset\mathbb Q(\zeta_q)^+\) its degree-9 real
subfield, and \(L'=E(\sqrt{-q})\), cyclic of degree 18.
The prime 2 splits completely in \(L'\): its order mod \(127\)
is 7, which is the index of \(L'\). A primitive root is 3, so
label the Galois group by \(j\in\mathbb Z/18\), with complex
conjugation adding 9. We use the exact actual oriented norm
\[
 \alpha=\prod_{d=q,q^2,\dots,q^{2h}}
 N_{\mathbb Q(\zeta_d)/L'}
 \big(\zeta_d^{-M} L F_{q^{2h}}(\zeta_d)\big),
 \qquad M=2^{\lfloor\log_2(q^{2h})\rfloor},\quad
 L=\operatorname{lcm}(1,\dots,q^{2h}).
\]
Assume \(n=q^{2h}\) is in Q3. The norm of the twist is 1,
and the rational norm of \(\alpha\) has exactly the
discriminant squareclass. Its norm to \(E\) is the actual
real push of #465/#490. Here \(\gamma\) will be integral
and a unit at all odd primes.

Use the label conventions and odd-prime vectors of #490.
At a dyadic label \(j\), \(\alpha\) is an odd unit. Write
\[
 u_j=((\alpha_j-1)/2)\bmod2,quad
 v_j=((\alpha_j^2-1)/8)\bmod2,quad
 a_j=v_2(\gamma_j)\bmod2,quad
 r_j=((\gamma_j/2^{v_2(\gamma_j)}-1)/2)\bmod2.
\]
The quadratic Hilbert symbol on \(\mathbb Q_2\) at
\((\gamma_j,\alpha_j)\) has exponent \(a_j v_j+r_j u_j\).
Complex places are silent; at odd places \(\gamma\) is a
unit. Applying the product formula to every translated probe
therefore gives, in \(\mathbb F_2[X]/(X^{18}-1)\), with
\(Y^*=Y(X^{-1})\),
\[
 \boxed{S_\gamma=A_\gamma v^*+R_\gamma u^*
   =\sum_{p\ne2} B_{\gamma,p}\widetilde X_p^*.}
\]
Here \(B\) is the quadratic residue bit vector of the
conjugates of the probe, and \(X_p\) contains the parities of
the actual \(\alpha\) at the places over \(p\). Any choices of
representatives of decomposition cosets give the same term.
For standard symbols and reciprocity see
[Milne, Class Field Theory, VI](https://www.math.mcgill.ca/darmon/courses/18-19/cft/refs/milne.pdf#page=252).

In the faithful part of the real degree-9 group the factor
is \(f=X^6+X^3+1\), irreducible over \(\mathbb F_2\). The joint
group has the **repeated** factor \(f^2=X^{12}+X^6+1\).
A nonzero prime summand modulo \(f\) forces complete splitting
in \(L'\): a nontrivial real decomposition element kills the
whole \(f^2\) component, and the remaining possible involution
\(X^9\) makes \(B\) divisible by \(1+X^9\), so divisible by
\(f\). The latter primes may still contribute modulo \(f^2\),
so vanishing only modulo \(f\) is insufficient for the test
below.

## 2. Exact probes and their independent Kummer coordinates

Use \(\gamma=\eta_0\), the first Gaussian period in the
degree-18 field. Exact multiplication gives
\(N_{L'/\mathbb Q}(\eta_0)=2^{20}\). The dyadic valuation
parities are supported at \(1,2,13,16\); direct calculation
gives
\[
 S_\gamma=1+X^6+X^{15}+X^{17},\qquad
 S_\gamma\bmod f^2=1+X^3+X^5+X^6+X^9+X^{11}.
\]
The second residue is a unit in the local ring
\(\mathbb F_2[X]/f^2\). These are actual dyadic digits, uniform
over the Q3 powers in question. In the first conductor,
evaluate the six surviving harmonic terms modulo 8 as in
#476. For every higher \(q\)-conductor the last layer kills the
individual terms in the trace of \(f_1=z^{-2}-z^2\) and of
\(u_1=z^{-3}+z^{-1}+z\), while the trace of \(f_1^2\) is
minus twice the odd relative degree. Its factor is consequently
5 modulo 8. There are an odd number of higher conductors.
The total normalized scalar exponent \((n-1)/(2\cdot9)\) is
even, so the odd scalar \(L/M\) drops modulo 8. The argument
does not perform a finite search through the degrees.

The map on cyclic conjugate squareclasses from the formal
group ring to dyadic valuation bits is multiplication by
\(A_\gamma\) with label inversion. Since \(A_\gamma\bmod f\ne0\),
it is injective on the \(f^2\) component (\(f\) is self-reciprocal).
Thus the actual Kummer space of this probe has a
12-dimensional \(f^2\) part, not merely the reduced
6-dimensional part.

For a second probe take the **ordinary real unit**
\[
 U=N_{\mathbb Q(\zeta_q)^+/E}
     (1+\zeta_q+\zeta_q^{-1}).
\]
The input is a unit since
\(1+\zeta_q+\zeta_q^{-1}=\zeta_q^{-1}(1-\zeta_q^3)/(1-\zeta_q)\)
and the numerator and denominator are associated primes.
Its normalized dyadic sign bits in \(E\) are
\((0,1,0,1,1,1,1,0,0)\), nonzero on \(f\).
Local square units in \(\mathbb Q_2\) have zero such bit.
This certifies a faithful six-dimensional ordinary-unit
Kummer space. Its valuations are zero, so it intersects the
first 12-dimensional space trivially by the injective
valuation map. The total auxiliary Kummer extension over
\(L'\) has degree \(2^{18}\).

Yet \(S_U=0\) in the full group ring. Indeed
\(N_{L'/E}\alpha\equiv1\pmod4\) in Q3, so \(u\) is duplicated
on the two orientation labels. The dyadic sign bits of the
real unit \(U\) are duplicated too. Their product is zero
in characteristic 2, and \(A_U=0\).
A nonzero prime term of the \(U\)-equation modulo \(f^2\)
must come from a prime split in \(L'\): a nontrivial real
decomposition element already kills it, and in the remaining
nonsplit quadratic extension the real unit becomes a square
in the quadratic residue field. At the ramified conductor
prime the full decomposition group kills the faithful mode.
At a split prime \(B_{U,p}\) is duplicated on orientation
labels, so lies in the nilpotent ideal modulo \(f^2\).
Consequently a nonzero \(U\)-term also requires
\(\widetilde X_p\bmod f\ne0\).

## 3. A conditional single-pair obstruction and a two-prime alternative

Assume the discriminant is a rational square. Suppose there
is just one rational prime \(p\) with a nonzero
\(\gamma\)-summand modulo \(f^2\), and at that prime exactly
two odd labels of \(\alpha\). The prime then splits in
\(L'\), and the two labels cannot be the conjugate pair
\(i,i+9\) (the residue modulo \(f\) would be zero).
The identity forces
\[
 B_{\gamma,p}=S_\gamma/(X^{-i}+X^{-j})\pmod{f^2}.
\]
There are exactly 144 possible residues for \(B_{\gamma,p}\).
Indeed \(\binom{18}{2}-9=144\); no two nonconjugate pair
vectors coincide in this component, because a nonzero
multiple of \(1+X^6+X^{12}\) of degree at most 17 has support
consisting of disjoint triples, while a difference of two
distinct two-place vectors has weight 2 or 4.
The first-level filter sees 36 pair choices, each with four
permitted lifts among the 64 possible lifts.

Now either \(B_{U,p}=0\) on the ordinary-unit component, or
the zero \(U\)-equation forces a **second distinct prime** with
a nonzero \(U\)-contribution. This second prime also splits
completely in \(L'\) and its real projection has a nonzero
faithful mode in the valuation column. Under the square
hypothesis both primes have odd support in at least two real
labels, hence belong to the exact primitive collision support
of #486. This alternative does not count a nilpotent
nonsplit prime as a second split prime.

In the first branch the allowable Frobenius elements in the
full auxiliary extension over \(\mathbb Q\) are precisely
restricted to a list of 144 elements out of a group of size
\(18\cdot2^{18}\): the gamma coordinate belongs to the displayed
list, and the six ordinary-unit coordinates are zero.
The 144 elements lie in eight translation orbits of size 18
(the gamma residues are units and \(X\) has order 18 modulo
\(f^2\)). This is a **necessary** filter, not existence or
nonexistence of an actual prime in those classes.
If there are additional gamma contributions modulo \(f^2\),
even ones invisible modulo \(f\), the one-prime division
formula must not be used.

## 4. Mixed two-prime degrees retain the repeated-mode test

For \(n=(127r)^2\) in Q3 with a prime \(r>3, r\ne127\),
define \(\alpha_{q\mid d}\) by the same oriented norm but
only over the conductors divisible by \(q=127\).
The omitted rational factor is
\(R_{\rm low}=R_r R_{r^2}\), so the actual discriminant
squareclass is
\(R_{\rm low}N_{L'/\mathbb Q}\alpha_{q\mid d}\).
If that product is a square, the omitted rational factor
is a norm from \(F=\mathbb Q(\sqrt{-127})\): the retained
factor is already such a norm, and rational squares are norms.
At a selected split prime, either its omitted valuation is
odd (an actual cross-cut cancellation under the square
hypothesis), or the parity column in the retained block is
even. In the latter case the exact pair criterion of §3
applies to that column. The omitted factor is not silently
discarded when asserting even parity.

The mixed dyadic digit has a simple exact formula. Write
\(\beta\) for the oriented bottom-conductor normalized norm,
and \(h_0=(q-1)/18=7\) for its relative degree. For
\(d=q r\), the CRT traces of \(f_1,u_1\) are
\(-\sigma_{r^{-1}}\operatorname{Tr}(f_1),
-\sigma_{r^{-1}}\operatorname{Tr}(u_1)\), respectively,
since the nonzero exponents are coprime to \(r\).
The trace of \(f_1^2\) is the negative of the shifted base
trace minus \(2h_0 r\): its two nonconstant exponents
contribute a Ramanujan factor \(-1\), while its constant
coefficient \(-2\) is multiplied by \(h_0(r-1)\).
Consequently, the elementary second symmetric sum of \(f_1\)
differs from that in the expansion of the inverse shifted
norm by \(h_0r\). The factor at \(qr\) is therefore
\(5(\sigma_{r^{-1}}\beta)^{-1}\pmod8\).
At \(qr^2\) the nontrivial trace exponents vanish and the
relative degree is even, giving 1. The factors at
\(q^2r\) and \(q^2r^2\) are also 1 by the last
\(q\)-layer and even relative degree. The pure factor at
\(q^2\) is 5. The odd scalar disappears because its total
exponent \((q^2-1)r^2/18\) is even. Multiplying all six
factors gives
\[
 \alpha_{q\mid d}\equiv
 \beta/(\sigma_{r^{-1}}\beta)\pmod8.
\]
Both binary local unit coordinates are additive under products.
If the class of \(r\) in the degree-18 group is \(c\), the
joint reciprocity word is multiplied by \(1+X^{-c}\).
In particular every nonidentity class of \(r\) in the
degree-9 quotient preserves the repeated faithful condition,
and the ordinary real unit equation remains zero.

For the actual composite \(635^2\), the class of 5 is
15 in degree 18 (6 in degree 9). The mixed word is
\(X^{11}+X^6+X^5+X^2\bmod f^2\), a unit. Its reduced cubic
mode is zero, but the repeated degree-nine mode remains.
The exact CRT check independently multiplies the full orbits
at \(127\cdot5\) and \(127\cdot25\) in a common unramified
dyadic ring. More generally each nonidentity class provides
this joint condition for all Q3 \((127r)^2\) in the class;
no assertion is made that the cross-cut alternative cannot
occur.

### Any number of extra prime factors away from 3

The same calculation applies to **every** odd-square Q3
degree \(n=q^{2h}N\), with \(q=127\), \((N,3q)=1\) and
\(N>1\), retaining the factors containing \(q\).
For \(d=qm\) with \(m\mid N\), all nonzero trace exponents
in the mod-8 calculation are coprime to \(m\). Their Ramanujan
multipliers are uniformly \(\mu(m)\). If \(s_2\) denotes
the shifted bottom trace of \(f_1^2\), the mixed trace is
\(\mu(m)s_2+2h_0(\mu(m)-\varphi(m))\); this follows from
the constant term \(-2\), which is multiplied by the actual
relative degree. For \(m>1\), \(\varphi(m)\) is even.
Thus the factor at \(qm\) is 1 if \(m\) is not squarefree,
and \(5(\sigma_{m^{-1}}\beta)^{\mu(m)}\) otherwise.
All factors at \(q^j m\), \(j\ge2, m>1\), are 1; the
pure higher factors again multiply to 5. There are
\(2^{\omega(N)}-1\) nonidentity squarefree divisors of
\(N\), so their factors of 5 cancel that last 5.
The actual scalar exponent \((q^{2h}-1)N/18\) is even.

In unit squareclass bits, inversion does not change the
word, so for every such composite degree the exact joint signal
is the prime-power signal multiplied by
\[
 \prod_{r\mid N,\ r\ {\rm prime}}(1+X^{-[r]}).
\]
Here \([r]\) is the exponent class in degree 18. The scalar
5 in the prime-power signal makes no difference because any
factor \(1+X^{-[r]}\) kills the constant vector. The faithful
modulo-\(f^2\) obstruction survives whenever each additional
prime has nonidentity class in degree 9; this need not hold
in degree 3. For \(3\mid N\) the trace exponents are not all
coprime, and this formula does not assert that case.
As in the two-prime case, retain the parity of the product of
omitted factors (those without 127) when using the equations
to test a square.

### The 3-power correction

When \(3\mid N\), the preceding Ramanujan computation
changes only the exponent \(-3\) in \(u_1\). Write
\(m=3^b t\), \((3,t)=1\). The difference
\(c_m(3)-\mu(m)\) is odd exactly for squarefree \(t\)
and \(b=1,2\): use \(c_3(3)=2\), \(c_9(3)=-3\),
and \(c_{3^b}(3)=0\) for \(b\ge3\).
These two layers actually exist because \(N\) is square.
At the corresponding two bottom-q conductors the
extra terms in the second unit bit are the period with
exponent \(-t^{-1}\) and the period with exponent
\(-(3t)^{-1}\), respectively. Higher q layers still kill
these traces. Therefore the same product of operators
\(\prod_{r\mid N}(1+X^{-[r]})\) applies, now to the
prime-power word with the second unit bit first
**modified by the dyadic period** \(\eta_{[-1]}\).
No change to the sign bit is needed.

The modified base word for the gamma probe is 1 modulo
the faithful factor \(f\); for the ordinary unit probe the
word is still zero. The exact CRT checks at \(127\cdot3\)
and \(127\cdot9\) give the two correction terms separately.
Consequently the full repeated-mode conclusion extends to
**all** odd-square Q3 degrees divisible by 127 in which
every other prime has nonidentity class in the degree-9
field, including those divisible by 3. In the consequent
square test the parity from omitted conductors is still
required, as in §4.

Run `python3 Yamamura/Research/check_joint_label_dyadic.py` with
python-flint 0.9.0. It checks the period norm, the actual dyadic
word, both probes' independent bits and the full list of residues.
The Lean module checks the repeated-factor identities and finite
correlation words, not the class-field bridge. The remaining
global obligation is to exclude all actual paired rows satisfying
the joint equations or find an independent odd rational
valuation. The single-pair case is narrowed, not eliminated.

## Lean verification status

`Yamamura.Research.JointLabelDyadic` compiles under Lean 4.36 and is kernel-checked: the degree-18 repeated faithful-factor identities (`X^6+X^3+1` squared), duplicate-factor product collapse, and the actual conductor-127 dyadic words (gamma word nonzero, ordinary-unit word zero, mixed variants) — the 12-bit recorded filter core. Registered as graph node `joint-label-dyadic-input`. Class-field and actual harmonic links remain written proofs.
