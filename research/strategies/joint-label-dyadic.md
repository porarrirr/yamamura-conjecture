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

Run `python3 Yamamura/Research/check_joint_label_dyadic.py` with
python-flint 0.9.0. It checks the period norm, the actual dyadic
word, both probes' independent bits and the full list of residues.
The Lean module checks the repeated-factor identities and finite
correlation words, not the class-field bridge. The remaining
global obligation is to exclude all actual paired rows satisfying
the joint equations or find an independent odd rational
valuation. The single-pair case is narrowed, not eliminated.
