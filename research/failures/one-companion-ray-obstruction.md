# One even companion can absorb all real-unit signs

[Issue #870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
graph node **odd-prime-witness**. Compare [#863](https://github.com/porarrirr/yamamura-conjecture/pull/863),
[#878](https://github.com/porarrirr/yamamura-conjecture/pull/878),
[#880](https://github.com/porarrirr/yamamura-conjecture/pull/880) and
[#882](https://github.com/porarrirr/yamamura-conjecture/pull/882).

The two constructions below are **separate**. The first is a statement about
possible residue characters at genuine rational primes. The second realizes
a stronger obstruction with an integral polynomial, but uses different
auxiliary primes. Neither changes the harmonic polynomial or computes
its discriminant. They refute an attempted inference from compressed data,
not Yamamura's conjecture.

## I. The character obstruction, without a circular-unit index assumption

Suppose $q\ge7$ is prime, $q\equiv3\bmod4$, $n=q^2$ and
$p\equiv1\bmod 8n$ is prime. In particular this includes safe primes
$q=2r+1$ with $r$ an odd prime. This residue class of $p$ is natural:
under a square hypothesis a lone split overlap $D=p$ must satisfy
$p\equiv1\bmod8$ by [the internal-pair argument, §5](../strategies/fixed-prime-pair-removal.md).
The cubic seed $p=6n+1$ in #878 is therefore not itself such an overlap.

Let $F=\mathbf Q(\zeta_n)^+$ be the maximal real subfield, $m=q(q-1)/2$
its odd degree, and $h$ a generator of $G=\operatorname{Gal}(F/\mathbf Q)$.
For **any** one prime $P$ over $p$ in $F$ there exist infinitely many
rational primes $\ell\equiv1\bmod8n$ and a prime $J$ of $F$ over $\ell$
such that, for **all** global units $u\in\mathcal O_F^\times$ at once,
$$
 \left(\frac uP\right)=
 \left(\frac uJ\right)\left(\frac u{hJ}\right).
$$
The two places are distinct and have different parents in
$\mathbf Q(\zeta_q)^+$: the restriction of $h$ generates a cyclic group of
order $(q-1)/2>1$. The difference of their indices is a generator, so no
nontrivial Fourier component is automatically killed by this two-term mask.

**Proof.** Put $U=\mathcal O_F^\times$ and
$T=\mathbf Q(\zeta_{8n},\sqrt u:u\in U)$. This is finite by the unit
theorem, Galois over $\mathbf Q$ by stability of the set of units, and
unramified away from $2,q$. Write
$V=\operatorname{Gal}(T/\mathbf Q(\zeta_{8n}))$ additively. It embeds into
the binary unit characters by its action on the square roots, hence is an
elementary abelian 2-group. Conjugation acts on these characters through $G$;
in particular the action of $h$ is independent of its lift.

Choose $v\in V$ to be a Frobenius over $p$ restricting to $P$.
Its character is exactly the residue symbol at $P$ (residue degree one).
Then $(1+h+\cdots+h^{m-1})v=0$, since the norm of a unit is $\pm1$
and $-1$ is a square modulo $p$. In $\mathbf F_2[G]$,
$$
 (1+h)(h+h^3+\cdots+h^{m-2})=1+\sum_{g\in G}g .
$$
Thus with $w=(h+h^3+\cdots+h^{m-2})v$ one has $v=w+hw$.
By Chebotarev choose arbitrarily large rational primes with a prime of
$T$ of Frobenius exactly $w$ (choose its conjugate as needed). They split
in $\mathbf Q(\zeta_{8n})$. Restrict that prime to $J$ and its $h$-translate
to $hJ$. This proves the identity, including every conjugate of every
relative unit. Restricting to the lower real field and translating its two
places by a common automorphism gives the corresponding identity for
any desired lower singleton over $p$.

This proves that the **real-unit characters alone** cannot exclude one
two-place companion. It is not a realization at the harmonic coefficients.
In fact prescribing $\ell\equiv1\bmod8$ this way gives no opposite
quadratic content correction in [§6, (9)](../strategies/fixed-prime-pair-removal.md);
one cannot impose this same profile simultaneously with all the other
harmonic signs. The next result allows the auxiliary primes to vary.

## II. Integral realization at a prescribed common prime

Let $q\ge5$ now be **any** prime, $n=q^2$ in strict Q3,
$L=\operatorname{lcm}(1,\ldots,n)$, $A=L F_n$, $K_i=\mathbf Q(\zeta_{q^i})$,
$A_i=A(\zeta_{q^i})$, $R_i=N_{K_i/\mathbf Q}(A_i)$, $i=1,2$.
Choose any prime $p\equiv1\bmod8q^2$ (not necessarily produced by an
existence theorem in a short interval), and any prime ideal $P_i\mid p$
in each $K_i$. Choose a generator $\tau_i$ of each full cyclic Galois
group, $D_*=2^a q^b$ with $a\ge3,b\ge1$, and a threshold $T\ge p$.

There exists an integral degree-$n$ polynomial $B$, matching the constant
and leading coefficients of $A$ exactly and **all** coefficients modulo
$D_*$, with
$$
 \big(B(\zeta_{q^i})\big)=P_i J_i\,\tau_i(J_i)\,H_i^2 .
$$
Here $J_i,H_i$ are degree-one prime ideals, over four pairwise distinct
rational primes $\ell_i,h_i>\max(T,R_1,R_2)$. In particular $B\ne A$. Thus:
* The two resultants are $p\ell_i^2 h_i^2$. Their product is a square and
  even their ordinary gcd is exactly $p$.
* Apart from $p$, precisely **one** further rational prime $\ell_2$
  contributes odd real upper places, and it has exactly two such places.
  Their indices differ by a generator. The two parent places are distinct
  since $(q-1)/2>1$.
* The two projections of $J_i,\tau_i(J_i)$ in the common degree-$2^{v_2(q-1)}$
  subfield are distinct, since $\tau_i$ restricts to a generator. Their
  two depths one are paired away at the first stage joining their positions
  in the internal-pair algorithm of #868. The auxiliary square has even
  depth and no support in the other layer. The full-depth surviving gcd
  in that algorithm is exactly $D=p$.

**Ray class lemma.** Write $K=K_i$, $\tau=\tau_i$, and let $C$ be the ray
class group modulo $qD_*\mathcal O_K$ (no real places). More generally,
allow $D_*$ to include powers of further odd primes $s\ne q$.
An ideal $I$ coprime to the modulus has
$$
 [I]\in 2C+(1+\tau)C
$$
if its positive absolute norm is $1\bmod8$ and a nonzero quadratic
residue modulo every such extra $s$. Indeed a character of the quotient
is a $\tau$-invariant quadratic ray character. A nontrivial one cuts out
a quadratic extension $M/K$ Galois over $\mathbf Q$ by equivariance of
Artin reciprocity. Its Galois group over $\mathbf Q$ is abelian: the
order-two kernel is central and the quotient cyclic. The only ramified
rational primes can divide $qD_*$. By Kronecker–Weber and the conductor
description of abelian extensions, $M$ lies in a cyclotomic field of
modulus supported on those primes, enlarging its $q$ exponent to at
least $i$. Over $K$ the $q$ component of that cyclotomic Galois group
has odd order, since it is the kernel of reduction from $q^c$ to $q^i$.
Every quadratic character of the remaining factors is induced from
modulo 8 and the odd primes $s$ themselves. On ideals of $K$ these
characters evaluate on the absolute norm (first check Frobenius at a
prime ideal). Thus all characters of the elementary abelian quotient
are trivial on $I$, which proves the lemma. This uses no assumption
on the 2-parts of class numbers.

**Apply the lemma.** First use only $D_*=2^a q^b$. The fractional ideal
$I_i=(A_i)P_i^{-1}$ is coprime to $2,q$ by the monomial reductions.
Its norm $R_i/p$ is $1\bmod8$, using the actual paired mod-8 calculation
in [#868 §5](../strategies/fixed-prime-pair-removal.md) and the prescribed
$p$. For fractional ideals the congruences mean those of units in the
corresponding local rings. By the lemma, write
$[I_i]=(1+\tau_i)c_i+2d_i$. In the two chosen ray classes $c_i,d_i$
take degree-one prime representatives $J_i,H_i$. Such representatives
exist above arbitrarily large distinct rational primes by the prime ideal
theorem in ray classes: prime ideals of absolute residue degree at least
two contribute only $O_K(\sqrt X)$ through norm $X$, negligible compared
with the positive ray-class main term. Since $K_i/\mathbf Q$ is Galois
these rational primes split completely in $K_i$.
By ray equivalence,
$$
 J_i\,\tau_i(J_i)\,H_i^2=I_i(c'_i),\qquad c'_i\equiv1\bmod qD_* .
$$
Then $B_i=A_i c'_i$ is integral by its displayed ideal factorization and
$B_i-A_i\in qD_*\,\mathcal O_{K_i}$ (check locally at the modulus and
use integrality everywhere else).

As in [#880](https://github.com/porarrirr/yamamura-conjecture/pull/880),
the evaluation map modulo $G=\Phi_q\Phi_{q^2}$ to the two integer rings
has cokernel $\mathbf Z[X]/(\Phi_q,\Phi_{q^2})\simeq\mathcal O_{K_1}/q$
because $\Phi_{q^2}(\zeta_q)=q$. The tuple $(B_i-A_i)/D_*$ therefore
lifts to some integral $J$ of degree $\le n-2$. Take
$$
 B=A+D_*(J-J(0)G).
$$
Here $G(0)=1$ and $\deg G=n-1$, giving both endpoints and the congruence.
The evaluations are exactly the prescribed $B_i$.

**Consistency with the content correction.** When $q\equiv3\bmod4$, the
quadratic contents in #868 §6 are $c_0=\ell_1,c_1=\ell_2$ for this model.
The projected ideals have exactly the two conjugate depth-one places at
$\ell_i$; the $p$ and $h_i$ contributions occupy only one place each.
In #868 (1) the two constant signs still differ: the local square classes
at $2,q$ are preserved, by the congruences and the fact that $A_i$ are
units there. The uniformizer symbol is supported only at those places
and the odd factors of the evaluated ideals; the complex places contribute
trivially. Thus the same product formula applies to the new values. After
removing the two contents, the contributions at $p$ agree because the
two labels are conjugate or equal and $(-1/p)=1$. The $h_i^2$ factors
give zero bits. Consequently
$$
 \left(\frac{q}{\ell_1\ell_2}\right)=-1,\qquad
 \ell_1\ell_2\equiv3\bmod4,
$$
where the second assertion uses quadratic reciprocity and
$\ell_i\equiv1\bmod q$. This is exactly the correction in #868 (9).
The ray argument did **not** prescribe $\ell_i\equiv1\bmod8$.

For either layer put $V_i=B_i\overline{B_i}$ in its real field. This is
totally positive, and the congruence preserves $V_i\equiv1\bmod4$ at
every place over 2 by the inverse-pair expansion in #868 §5. The dyadic
fields are unramified over $\mathbb Q_2$; adjoining the square root of
a unit congruent to 1 modulo 4 is split or unramified there, so its local
Hilbert symbol against any unit is trivial. At odd places the symbol
against a unit records only the parity of $V_i$'s depth. At each real
embedding positivity kills the sign. Hilbert reciprocity therefore
shows directly that the real pair at $\ell_i$ supplies the same signs
as the singleton at $p$ for **every** real unit of that layer.
No assumption about the individual values of $\ell_i$ modulo 8
is needed for this conclusion.

## What more can be matched, and what cannot

* If the prescribed $p$ actually has in each $(A_i)$ exactly one place
  of depth one over $p$, namely $P_i$, and each $R_i/p$ is a quadratic
  residue unit modulo $p$, one may also include any power of $p$ in $D_*$.
  Indeed $I_i$ is then coprime to $p$, and the additional character in
  the lemma is trivial. Such a seed is **not** asserted to exist.
* Further odd primes $s\ne p,q$ at which both $A_i$ are units may be
  included to arbitrary precision if **both** $R_i/p$ are quadratic
  residues modulo $s$. These conditions are also necessary for this
  particular model at such primes since its two norms are $p$ times
  squares. No first-band information is assumed in the basic construction.
  In particular if $n/2<s<n$ is prime, the actual reduction is a monomial
  so each $R_i$ is a square unit modulo $s$; adding that $s$ would require
  $(p/s)=+1$. A first-band nonresidue test for the prescribed $p$ escapes
  this obstruction. This observation needs no prime-distribution claim.
* If one gives up the size restriction and does **not** prescribe $p$,
  Dirichlet's theorem gives $p\equiv1$ modulo $8q^2$ times the product
  of all first-band primes. The same construction then preserves all
  their jets to arbitrary finite precision. This puts no upper bound
  on $p$ and does not obstruct the cheap-overlap exclusion in #882.
* The exact harmonic derivative is **not** preserved. The product is a
  square resultant against the **fixed** $G$, not a square discriminant
  of $B$. The construction neither supplies a harmonic counterexample nor
  excludes an argument using the missing first-band information.

The argument is on paper. It uses the standard ray class existence and
reciprocity theorems, Chebotarev and Kronecker–Weber (for background see
[Milne, Class Field Theory](https://www.jmilne.org/math/CourseNotes/CFT.pdf)).
`Yamamura/Research/OneCompanion.lean` verifies only the odd-orbit
binary sum and inversion identity, by `lake env lean
Yamamura/Research/OneCompanion.lean`. The Kummer, ray class, reciprocity
and polynomial-realization steps are paper proofs.
