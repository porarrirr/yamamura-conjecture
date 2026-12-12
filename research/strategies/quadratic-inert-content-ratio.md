# The entire quadratic-inert sign ratio and the exact 17-adic branch

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7651931293), extending [#765](https://github.com/porarrirr/yamamura-conjecture/pull/765) and [#784](https://github.com/porarrirr/yamamura-conjecture/pull/784).
The arbitrary-depth formulas concern the actual prime-power conductor
setup. The reduction at 17 concerns the fixed constant-one harmonic
weights. It is not a pointwise theorem for every prescribed degree.

## Complete inert sector for even prime powers

Let $n=q^{2e}$, $q\equiv3\bmod4$, $q$ prime, $e\ge1$, $A=L_nF_n$,
and $K=\mathbb Q(\sqrt{-q})$, the quadratic subfield of each
$E_i=\mathbb Q(\zeta_{q^i})$. Write
$$
 C=\prod_{i=1}^{2e}N_{E_i/K}(A(\zeta_{q^i})),\qquad
 W=N_{K/\mathbb Q}(C),\qquad c=\operatorname{cont}_{\mathbb Z}(C),
$$
where the content is the positive gcd in any integral basis of
$\mathcal O_K$. For an odd prime $p\ne q$ inert in $K$, let $\chi$
be the residue quadratic character and $s=-\chi(-1)$.
Write each stationary unramified orbit weight as $p^{d_j}u_j$ with
$u_j$ a unit, and put
$$
 m=\#\{j:d_j\ {\rm odd}\},\qquad
 B=\prod_{d_j\ {\rm odd}}\chi(N(\overline{u_j})).
$$
Here each residue norm is down to $\mathbf F_p$. Then the two original
Hasse signs, for weights $A$ and $(1-X)A$, are exactly
$$
 (\epsilon_U,\epsilon_V)=(s^mB,B),\qquad
 m\equiv v_p(W)/2\equiv v_p(c)\pmod2.
$$
This holds whether or not the full determinant is locally square.
In particular the **entire inert contribution to their ratio** is
$$
 \prod_{\substack{p\mid c,\ p\equiv1\bmod4\\(p/q)=-1}}
     (-1)^{v_p(c)}.
$$
This is a condition on the original critical weights, not a replacement
by independent arbitrary local signs. The factorization of $c$ is not claimed
to be easy; at split primes the rule concerning content does not apply.

Indeed each Frobenius orbit in conductor $q^i$ has degree
$f_j=\operatorname{ord}_{q^i}(p)\equiv2\bmod4$:
the whole cyclic group has exactly one factor of 2 and $p$ projects
nontrivially to its quadratic quotient. Thus $\sum_j f_jd_j/2$ gives the
stated parity. At an inert prime $\mathcal O_{K,p}$ is unramified
quadratic, its valuation is the minimum of the two integral coordinate
valuations, and its norm doubles that valuation.

For the individual signs, an even-depth block can be made unimodular
by square scaling. It contributes +1. An odd-depth block is $p$
times a unit trace form. The determinant of an unweighted residue
trace form has character $(-1)^{f_j-1}=-1$: a Frobenius step
cyclically permutes the rows of the embedding matrix whose determinant
squares to the trace determinant. Weighting multiplies the determinant
by $N(\overline{u_j})$. Diagonalizing the unit form over $\mathbb Z_p$
and using the odd-prime Hilbert symbol formula therefore gives for the
odd-depth block
$$
 \chi(-1)^{f_j(f_j-1)/2}
       \chi(\det T_{u_j})^{f_j-1}
   =-\chi(-1)\chi(N(\overline{u_j})).
$$
Cross-block determinant Hilbert symbols are trivial because all
determinant valuations $f_j d_j$ are even. For the second form the
extra unit marker is $s$: for $r=p^{f_j/2}$ we have $x^r=x^{-1}$,
and $(1-x)^{r-1}=-x^{-1}$. Since the odd order of $x$ divides $(r+1)/2$,
$$
 \chi(N(1-x))=(-1)^{(r+1)/2}=s.
$$
Thus each odd-depth block of the second form contributes exactly the
underlying norm-unit character. This proves both signs, not only their
ratio. The total product of the residue trace determinant characters
is +1, since its exponent is $\sum_j f_j/2=(n-1)/2$, which is even.
Also $W$ and the full discriminant differ by a rational square,
so in the inert sector full local squareness is equivalent to the
product of all norm-unit characters being +1.

## Lower bands 1–10: the only possible nontrivial inert-ratio site

Suppose $p\le n$, put $\nu=\lfloor\log_p n\rfloor$ and
$b=\lfloor n/p^\nu\rfloor$. On stationary roots, $z=x^{p^\nu}$
permutes the nontrivial $n$-th roots, and the leading residue of $p^\nu F_n$
is $a_b(z)=\sum_{j=1}^b z^j/j$. An inert contact is reciprocal: its orbit
contains its inverse. If $p\equiv3\bmod4$ it cannot change the ratio
regardless of the number or depth of contacts. For $p\equiv1\bmod4$,
$b\le10$, the short polynomial $a_b(z)/z$ and its reciprocal must have
an irreducible common factor of degree $2\bmod4$ whose roots have odd
prime-power order. For $b=1,2$ the degree alone rules it out.
For $b=3,\ldots,10$ the exact integer reciprocal resultants are checked
against their full prime factorizations (all primes below $2^{64}$).
Reduction and factor tests at their eligible primes leave just the
quadratic orders $(b,p,\operatorname{ord} z)=(4,5,6),(7,17,9)$ and
$(8,1827395993,53746941)$, of which only order 9 is an odd prime power.
Thus the only possible nontrivial inert ratio in these bands is
$p=17$ at $n=9^e$ in Band 7. This statement neither eliminates
the split sector nor claims neutrality for $b>10$ or $p>n$.

## All powers of 9 at 17, not just a list of sampled degrees

At 17 the residue degrees for conductors 3, 9, 27 are 2, 2, 6,
and are at least 18 for conductor at least 81 (the lift starts
at $v_3(17^2-1)=2$). For $n\ge81$ all contacts can therefore be sought
using just the nontrivial 27th roots if $n\ge729$, or the same set
at $n=81$. Among all 16 first bands, the only common factor is the
single order-nine quadratic $g=z^2+4z+1$ in Band 7; $n=9$ is checked
separately with the constant retained. Outside Band 7 there are no
17-adic collisions and both Hasse signs are +1.

In Band 7 necessarily $\nu\ge2$, so the constant term vanishes
modulo 289. The unique lift of the contact factor is
$z^2+157z+1$ modulo 289. Put $w=z^{-1}=132-z$, which is also
the inverse-Frobenius change since $17\equiv-1\bmod9$.
The complete second leading band is $b'=\lfloor n/17^{\nu-1}\rfloor$,
$119\le b'\le135$. In this quotient the relevant sum is
$$
 \sum_{j=1}^{b'}c_jw^j,\qquad
 c_j=
 \begin{cases}(j/17)^{-1}&17\mid j,\\17j^{-1}&17\nmid j.\end{cases}
$$
All 17 rows are divisible by 17, and their residue norms after
division are
$$
 10,10,8,15,13,12,15,10,14,9,15,3,5,7,4,16,9.
$$
None vanish, so the two geometric depths are exactly one.

For the remaining norm let $a$ be the monic rescaling of $a_7$,
write $G=(z^n-1)/(z-1)$ and $h=G/g$. Compute $h$ modulo $a$ by
first reducing $z^n-1$ modulo $(z-1)ga$ and then dividing by $(z-1)g$.
Apart from a factor $z$, the latter modulus has factors of
degrees 1 and 2 and multiplicities at most 2. Powers of $z$ on
the unit factors therefore have period dividing $17(17^2-1)=4896$;
on the factor $z$ they vanish for every positive exponent.
The leading coefficient power and resultant exchange sign depend on the
same residue. The complete eight residues of $9^e$ modulo 4896 give
the regular angular values $11,3,6,14$ repeated, all nonsquares.
Thus **whenever the discriminant is locally square in Band 7,
the angular product over the contacts is nonsquare and the signs
are exactly $(+,-)$**, never $(-,+)$. If the full simultaneous target
holds at such a degree, the other collision primes would have to
supply aggregate $(-,-)$, not merely a negative ratio.

An actual strict-Q3 anchor is $n=9^{322}=3^{644}$. At 17 the
second band is 130, the normalized divided value is $13+9z$,
and the contact, regular, and full angular units are $3,3,9$.
Its valuation is 2 and its pair is $(+,-)$. At 7 the first band
is 3, the weight has no contacts, and the full unit is 5, so
the actual discriminant is nonsquare at an independent prime.
All these results recur simultaneously infinitely often:
restrict the exponent $e$ to $322\bmod24$ (periods 8 and 6 for
the small quotients modulo 4896 and 336). Recur to the anchored
open windows for $\log_2(9^e),\log_7(9^e),\log_{17}(9^e)$ modulo 1,
by simultaneous recurrence of a torus rotation within that
progression. All anchor inequalities are strict. The leading
digits and the finite norm data remain the same. This does not
give a claim about the other collision primes.

## Checks and first open obligation

Replay:

    python3 Yamamura/Research/check_quadratic_inert_ratio.py
    python3 scripts/verify.py

Python/FLINT and SymPy check the full resultants, reciprocal orders,
16 first bands, 17 second digits, eight regular units and a
separate Horner calculation at the actual anchor. The Lean 4.36
module checks half-valuation parity, the complete divided-digit
norm table, and the strict anchor inequalities and residues.
The trace-form proof, finite-field selection and infinite recurrence
are written arguments, not formalized endpoints.

Remaining: control the other odd collision primes, especially split
quadratic primes where one must couple the two embeddings and their
angular data. The total inert ratio alone cannot determine the
ordered two-sign pair. No universal exclusion of the specified
simultaneous target is proved here.
