# Primitive periods and adaptive cutoff recover dyadic contrasts

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7562444951)),
#465/#466/#471. Mathematical research, exploration.

The cutoff for deciding which actual conductor factors are pushed into
a fixed field need not equal its conductor. Taking advantage of that
distinction repairs both the cancelled \(3\)-power layers and the
vanishing multipliers of extra degree primes. This proves a signed
support criterion, not a rational nonsquare criterion.

## 1. Primitive-period module for a nonsquarefree conductor

Let \(E\) be an odd-degree abelian field of minimal odd conductor \(f\),
with 2 split completely. Put \(G=(\mathbb Z/f)^\times\), \(H=\operatorname{Gal}(K_f/E)\)
and \(C=G/H\). Write
\(\eta=\operatorname{Tr}_{K_f/E}\zeta_f\); its translates modulo
2 are viewed as functions at all dyadic places of \(E\).
For every \(\ell^a\parallel f\) with \(a\ge2\) put
\(U_\ell=\ker(G\longrightarrow(\mathbb Z/(f/\ell))^\times)\), of
order \(\ell\), and use \(\overline U_\ell\) for its image in \(C\).
Minimality of \(f\) means each image has order \(\ell\).

The exact module spanned by the translates of \(\eta\) is
\[
 \mathbb F_2[C]/(N_{\overline U_\ell}:\ell^2\mid f),
 \qquad N_U=\sum_{u\in U}u.
\]
Proof: for \(f=\ell^a\), the evaluation functions at primitive roots
indexed by the primitive exponents have the following complete
relations. A polynomial supported on those exponents, degree
less than \(\ell^a\), vanishes at all primitive roots iff it is
divisible by
\(\Phi_{\ell^a}(X)=\sum_{j=0}^{\ell-1}X^{j\ell^{a-1}}\).
Write the quotient in degree less than \(\ell^{a-1}\). Its coefficients
at exponents divisible by \(\ell\) must be zero, since the product
blocks are disjoint. Thus the relations are exactly the translates
of \(N_{U_\ell}\). For \(a=1\) there is no relation, since the original
polynomial has constant coefficient 0 and degree at most \(\ell-1\).
For general \(f\), CRT decomposes the primitive evaluations into the
tensor product of these local evaluation maps, so the kernel is
the sum of the extended local relation spaces. The argument works
over \(\overline{\mathbb F}_2\), and descends to \(\mathbb F_2\)
since ranks of binary matrices are unchanged by field extension.

One must not simply take invariants of an exact sequence:
\(|H|\) can be even. Instead \(N_{U_\ell}\) is a commuting
idempotent in \(\mathbb F_2[G]\), and the relation space is
the kernel of \(P=\prod_\ell(1-N_{U_\ell})\).
The coset-indicator subspace is preserved by every factor; on it
\(N_{U_\ell}\) acts as \(N_{\overline U_\ell}\) (the fibre size is
odd). Restrict the projector identity to that subspace.
The evaluation functions there have values in \(\mathbb F_2\) since
2 splits in \(E\). Evaluating at all primitive roots is exactly
testing all dyadic places, which proves the module assertion.

For cyclic \(C\) of order \(m\) this gives primitive rank
\(m\prod_{\ell^2\mid f}(1-1/\ell)\): characters must have full
\(\ell\)-part of order for every indicated \(\ell\).
For arbitrary odd \(C\), primitive characters are exactly the
characters nontrivial on all the \(\overline U_\ell\).
They exist by choosing the parts on separate Sylow subgroups.
Moreover they separate points of \(C\): for a nonidentity
\(c\), choose an \(\ell\) where it has a nontrivial part,
and in the dual \(\ell\)-group avoid the at most two proper
annihilator subgroups (that of \(c_\ell\) and of \(\overline U_\ell\),
when required). Two proper subgroups cannot cover a group.
This also proves that \((1+c)\eta\) is nonzero for \(c\ne1\).

## 2. Adaptive trace theorem for odd-square Q3 degrees

Let \(n=s^2\) be in Q3 with \(f\mid n\), and use the same field \(E\).
For **any** cutoff \(D\) with \(f\mid D\mid n\) form the positive
element \(T_D\) by pushing the actual \(V_d=|L F_n(\zeta_d)|^2\)
into \(E\) for \(D\mid d\mid n\), and treating the other rational
norm factors \(R_d\) as scalars as in #471. Its rational norm
still has exactly the discriminant squareclass, since \([E:\mathbb Q]\)
is odd. Only the choice of which actual factors supply relative
rather than scalar data changes.

Write \(a=v_3(f)\) and \(b=v_3(n)\). Minimality and odd degree give
\(a=0\) or \(a\ge2\). Let
\[
 u=\prod_{\substack{r\mid n,\ r\text{ prime}\\r\nmid 3f}}r .
\]
Pick \(D=fu\) if \(b=0\) or \(b=a\ge2\), \(D=9fu\) if \(a=0<b\),
and \(D=3fu\) if \(b>a\ge2\). These all divide \(n\).
The dyadic vector is as follows, with \(\boldsymbol 1\) the scalar
vector and \(\eta_{\rm imp}=\operatorname{Tr}_{K_f/E}\zeta_f^3\):
\[
\begin{array}{c|c|c}
 \text{case}&D&\tau(T_D)\\\hline
 b=0&fu&[u^{-1}](1+[3])\eta\\
 a=0<b&9fu&[(3u)^{-1}]\eta+\mu(f)\boldsymbol 1\\
 b>a\ge2&3fu&[u^{-1}]\eta\\
 b=a\ge2&fu&[u^{-1}](\eta+\eta_{\rm imp})+c_f(3)\boldsymbol 1 .
\end{array}
\]
All coefficients here are taken modulo 2.

For the proof, the first nontrivial real norm digit is the one in
#465/#471: it is the sum of the two full cyclotomic traces at
exponents 1 and 3, since powers of 2 act trivially in \(E\).
Raising any already included non-3 conductor exponent kills both
traces: trace first over the last local prime-power layer, which
fixes \(E\), and use the nonzero numerator frequency there.
Each remaining coprime squarefree factor contributes its Ramanujan
sign (odd) and a rotation by its inverse. In the first and fourth
cases only \(d=D\) remains. In the second and third cases exponent
1 is killed by the extra 3-layer, while exponent 3 descends through
one layer, with relative trace factor 3, odd. Any further 3-layer
in \(d\) kills that trace as well. The descended conductor in the
second case is \(3fu\), in the third it is \(fu\). This proves
the displayed relative terms.

For the scalar terms, the total of \(c_d(1)+c_d(3)\) over
\(d\mid n\) is zero (since \(n>3\)); removing \(d=1\) changes
nothing modulo 2. Thus the scalar contribution is the sum over
the selected divisors. The same exponent analysis gives
\(0,\mu(f),0,c_f(3)\) respectively, where the signs from \(u\)
are odd and hence immaterial. In the fourth case \(\eta_{\rm imp}\)
is fixed by the last 3-layer, and both it and the scalar are
annihilated by the primitive projector; the primitive term survives.

It follows that this adaptive cutoff always gives a nonzero
dyadic vector if \(3\mid n\), or if \(3\nmid n\) and \([3]\ne1\).
In the second case, if \(f\) is squarefree the shifted primitive
period cannot equal the scalar vector, which is the sum of all
the distinct independent period vectors. If \(f\) is not squarefree
the scalar in that case is zero. In the first case use separation
by primitive characters, and in the other two use the primitive
term. This is sharp within these pushes: if \(3\nmid n\) and
\([3]=1\), each individual relative digit vanishes (the exponent
3 is an automorphism fixing \(E\)), and every rational factor has
zero scalar digit, so no cutoff fixes that case.

In particular no extra degree prime's class can now annihilate
the vector: including that prime once in the cutoff replaces a
sum of two phases by just a phase. For nonminimal cutoffs \(3fu\)
and \(9fu\), it is the **descended** period that matters.
These operations do not change the rational discriminant squareclass.
They do not forbid paired valuations or square angular units
at the selected prime, as #471 exhibits in a diagonal sector.

## 3. Actual cubic and quintic certificates

**Cubic conductor 63.** Combine the cubic labels of 2 mod 9 and
3 mod 7 by addition. In the basis \((1,\eta_0,\eta_1)\),
the trace Gram determinant is \(63^2\);
\(\gamma=2-\eta_0+\eta_1\) has absolute norm 8 and a single
dyadic zero slot, so its sole ideal valuation is 3.
For every Q3 \(n=3^{2h}7^{2j}\), \(h,j\ge1\), the adaptive
cutoff is 63 for \(h=1\), 189 for \(h>1\).
The same nonzero dyadic vector \((1,0,1)\) in the order of
gamma supports is obtained in both cases. In the boundary
case the imprimitive trace is scalar and cancels the displayed
scalar correction. This is a pointwise signed-support result
over the whole family, not a finite-range verification.

At \(n=441,1750329,423801\) independently replay the complete
below-degree filters for these relative columns. The contribution
is \((0,1,1)\) compared to total contrasts \((1,1,0)\), leaving
\((1,0,1)\) above degree in all three cases. Eligible prime orders
must be odd mod 9 and 7; splitting in the diagonal leaves
classes \(\{1,4,16\}\) mod 63. The Hilbert ratio proof
is the same as #471. Local gamma supports give an auxiliary
\(A_4\) field, so the involution classes have density
\(3\cdot3/(36\cdot4)=1/16\); existence is by reciprocity, not
density. The exact checks find one below-depth-one root for
\(441\) and two each for \(1750329,423801\). At \(441,p=883\) the complete
actual critical gcd is \(X+103\), of order 441 and exact
depth one with signed vector \((1,1,0)\). This is an
odd rational valuation on an actual selected prime (not
a new degree frontier). At \(1750329\) the earlier cutoff
63 gives zero; raising to 189 restores the vector. It is
also restored at \(423801=(21\cdot31)^2\) by including the
extra prime 31, whose identity class annihilates the old cut.

**Quintic conductor 275.** Use the quintic labels of 2 mod 25 and 11, with weights 1
and 4 respectively. The primitive module has rank four.
In the basis \((1,\eta_0,\eta_1,\eta_2,\eta_3)\), the dyadic
generator with coefficients \((-2,-3,-2,4,0)\) has absolute
norm \(32768\) and one dyadic zero slot. For actual Q3
\(n=165^2=27225\), cutoff \(2475=9\cdot275\) gives the
vector \((1,0,1,1,1)\) in gamma-support order. For the
then-active conductors the 36 eligible below-degree gcds
are trivial, leaving above-degree signed support. The
admissible prime classes mod 275 are \(1,16,86,246,256\).
The elementary abelian radical of ratio squareclasses
has dimension four (the even augmentation module);
nonidentity Frobenius has pool density \(5\cdot15/(200\cdot16)=3/128\)
using the same abelian intersection argument. No angular
witness is claimed.

**Additional strict trace checks.** At conductor 307,
both [2] and [3] are trivial. Actual Q3 \(848241=(3\cdot307)^2\)
has zero digit for cutoff 307 and a nonzero one for cutoff
\(9\cdot307\). No dyadic norm generator is claimed in that
field. Conversely actual Q3 \(643^2\) with the cubic
field of conductor 643 also has both [2] and [3] trivial, but
3 is absent from the degree. Both possible cutoffs give zero.
At conductor \(513=27\cdot19\) the cyclic diagonal
degree-nine data give primitive period rank six and imprimitive
period rank two, independently checking the projector split.

The arithmetic proofs above use no RH/GRH. Example checks
do not prove that all odd square degrees admit a suitable
field, or that selected primes have odd rational valuation
or nonsquare unit. The next substantive goal is to constrain
the simultaneous signed columns obtained from these adaptive
cuts, or find an independent global obstruction.

Replay: python3 Yamamura/Research/check_primitive_dyadic_projector.py
(SymPy and python-flint); lake exe cache get;
python3 -m unittest discover -s tests; python3 scripts/verify.py.
The Lean module checks the complementary-projector kernel
identity and small contrast/cutoff facts; all cyclotomic/Kummer
bridges above are paper proofs with exact arithmetic checks.

## Lean verification status

`Yamamura.Research.PrimitiveDyadicProjector` compiles under Lean 4.36 and is kernel-checked: the complementary-idempotent product kernel criterion `(∏(1−eᵢ))·v = 0 ↔ v ∈ ∑ eᵢ·image` — the primitive projector kernel identity without fibre-size hypotheses, plus exact trace contrast arithmetic. Registered as graph node `primitive-dyadic-projector-input`. Cyclotomic, finite-field, and class-field bridges remain unformalized.
