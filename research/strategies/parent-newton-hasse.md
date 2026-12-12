# Recover both tame Hasse invariants from parent Newton endpoints

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7652048248).
Builds on #719, #755/#762, #774, #783, #784 and #786.
The actual fixed-degree computation #777 is complete; this is
a uniform local reduction at prime-square degrees, not a new
finite scan or a global squareclass selector.

Let \(n=q^2\) for an odd prime \(q\). Write \(A=L_nF_n\).
Let \(p\ne q\) be odd and \(f=\operatorname{ord}_q(p)\).
The two forms are the rational-local trace forms on the
nontrivial \(n\)-th roots, with weights
\(a_z=A(z)\) or \(b_z=(1-z)A(z)\). All weight values are
nonzero; the statement applies more generally to any nonzero
integral weights from an integer polynomial. The published
irreducibility of \(F_n\) implies the condition for the actual
weights. Here \(1-z\) is a unit because \(p\ne q\).

For each parent orbit choose a primitive \(q\)-th root
\(y\) in the unramified degree-\(f\) field \(K\).
For \(w=a,b\) use the complete relative packet
\[
 P_{y,w}(T)=(T+w_y)\prod_{x^q=y}(T+w_x).
\]
There are \(q+1\) geometric slots in the packet. The upper
part is a relative norm, so its coefficients are in \(K\)
even in the inert case. The lower factor may simply be
multiplied into the packet afterward.

## 1. Endpoint units, not individual root units

Put \(c_k=[T^{q+1-k}]P_{y,w}\). Let the weight depths be
sorted in nondecreasing order. If the first \(k\) weights
end at a strict depth boundary, the corresponding subset
is the **unique** lowest-valuation term of \(c_k\).
Indeed any other subset of size \(k\) replaces at least
one weight of depth at most the boundary by one strictly
above it. Hence at that endpoint, the coefficient valuation
equals the sum of the first \(k\) depths and its normalized
residue equals the product of their unit residues.
At indices internal to a tied block cancellation can raise
the depth, but the coefficients cannot go below the line
connecting its two endpoints.

Thus the lower Newton vertices of \((k,v_p(c_k))\)
identify the depth blocks. For a block of length \(m\)
and slope \(d\), the ratio of the consecutive normalized
endpoint residues gives \(U_{y,d,w}\), the product of all
unit residues at that depth in the packet. Because the
twist is a unit at every root, **the same vertices work for
both forms**, even if interior cancellations are different.
Only one Newton polygon is needed. Taking finite precision
with \(P_{y,a}(0)\not\equiv0\pmod{p^M}\) suffices for endpoint
values and their normalized leading residues: all weights
are integral and every vertex height is at most the final one.

The packet can be formed without adjoining upper roots.
In \(\mathbf{Z}/p^M[X]/\Phi_{q^2}\), multiply the \(q\)
conjugate factors for \(X\mapsto X^{1+jq}\),
\(0\le j<q\), with the chosen weight polynomial plus
\(T\). Compute over the integers first to see that the
normal-basis result has only exponents divisible by \(q\)
(the norm lies in the parent field); that congruence is
preserved under reduction. Relabel \(X^q=Y\), evaluate only
on a parent root, and multiply by its lower factor. The
relative circuit also works with bounded \(T\)-jets.

## 2. The trace factor works in both relative regimes

For a local Frobenius orbit above \(y\) let \(r\) be its
relative size, \(1\) for the parent or for a split upper
slot and \(q\) for an inert upper fibre. Both sizes are odd.
The corresponding unramified field has degree \(fr\) over
\(\mathbf Q_p\). If its weight is \(p^d u\), the unit trace
Gram diagonalizes over the integers at odd \(p\), then all
its \(fr\) pivots are scaled by \(p^d\). Their unit
determinant has character
\[
 (-1)^{fr-1}\chi_{\mathbf F_{p^{fr}}}(\bar u).
\]
The first character is that of the trace pairing:
a square root of its determinant is the determinant of
an embedding matrix, on which Frobenius acts by an
\(fr\)-cycle. The weight contributes its norm; the
prime-field quadratic character of a norm equals the
quadratic character in the extension.

For a parent block of length \(m\), the parity identity
\(fr-1\equiv(f-1)r\pmod2\) for odd \(r\) yields
**exactly** \(fm\) diagonal slots at depth \(d\), with
total unit character
\[
 h_{y,d,w}=(-1)^{(f-1)m}\chi_{\mathbf F_{p^f}}(U_{y,d,w}).
\]
This uses no distinguished upper branch, and it permits
mixed depths and arbitrarily many contacts. It covers
fully split, relatively split with nonsplit parents, and
inert relative fibres in the same formula.

## 3. The two complete Hasse signs

Let \(k\) be the total number of odd-depth slots, counted
with multiplicities \(fm\). Let \(O_w,E_w\) be the products
of the block characters over odd and even depths,
respectively. Then
\[
 \begin{split}
 v_p(\det T_w)&=\sum d f m,\
 \chi(\text{normalized determinant unit})&=O_w E_w,\
 \operatorname{Hasse}(T_w)
 &=\chi_p(-1)^{\binom{k}{2}}O_w^{k-1}E_w^k .
 \end{split}
\]
At \(k=0\) the unit products involving odd slots
are 1. The formula counts Hilbert-symbol pairs:
an odd-depth diagonal slot sees \(k-1\) odd slots,
an even-depth slot sees \(k\), and every odd/odd pair
contributes \(\chi_p(-1)\).
For a locally square determinant, \(k\) is even and
\(O_w=E_w\). No local square assumption is needed for
the general formula.

The total twist determinant is multiplied by
\(\prod_{z\ne1}(1-z)=n=q^2\). Thus its total character
is 1. The ratio of the two Hasse signs is the product of
the twist characters on odd-depth slots, **even if the
determinant is nonsquare**: when \(k\) is odd the even
slots appear in the pair formula, but the even and odd
twist products have the same character.

### Corank two at a fully split place

Suppose precisely two weights have positive depth, both
are odd, and the full determinant is locally square.
Compute the first two packet jets (subscript is the
coefficient of \(T^j\)) and use \(C_y=P_{y,a}(0)\).
In the horizontal case there are two zero parents;
multiply their individual first packet jets by the
second scalar jet of \(\prod_y(C_y+T)\).
In the vertical case there is one zero parent; multiply
its second packet jet by the first scalar jet of that
same parent norm. In either case the product is the
regular unit product, since any marked coordinate
has the unique term that omits all its zero weights.
Use the analogous weighted packet jets for the second
sign. The nonzero parent constant factors change by
squares, because the parent packet twist has norm
\((1-y)^2\). One may use the same scalar regular product
for both signs. The signs are the characters of the
negatives of these two regular products. In horizontal
rank two the product of the two packet-jet evaluations
can also be taken as the resultant modulo \(p\) on the
monic quadratic parent contact factor. This proves a
two-jet sign refinement of the support gates in #783.
If both positive depths are even, both signs are +;
if depth parity or local squareness is not known, use
the Newton formula rather than assuming this shortcut.

## 4. Even parent degree: the ratio needs just the scalar valuation

When \(f\) is even, each local field degree \(g=fr\)
is even. Its halfway Frobenius inverts the nontrivial
root \(z\): its multiplicative exponent is the unique
element of order 2 in the cyclic unit group of its
prime-power conductor. Put \(B=p^{g/2}\). In the residue
field
\[
 (1-z)^{B-1}=-z^{-1},\qquad
 \chi_{\mathbf F_{p^g}}(1-z)=(-1)^{(B+1)/2}.
\]
The factor involving \(z\) drops because its order is
odd and divides \(B+1\), hence also \((B+1)/2\).
For both odd values \(r=1,q\) this sign equals
\(\epsilon=(-1)^{(p^{f/2}+1)/2}\), since only the base
modulo 4 matters. Each odd-depth orbit contributes one
copy of \(\epsilon\); modulo 2 their number equals the
total geometric depth in the parent packets (every
relative size is odd). Therefore **at every even-parent
prime, irrespective of local squareness**,
\[
 \operatorname{Hasse}(T_b)/\operatorname{Hasse}(T_a)
 =\epsilon^{v_p(\operatorname{disc}(F_n))/f}.
\]
Indeed the determinant of the unweighted regular trace
form has the same valuation as \(\prod_{z\ne1}A(z)\);
the rational discriminant divides that product by
\(L_n^{n-1}\) and multiplies by \(n\) up to sign.
Since \(p\ne q\) and \((n-1)/f=(q+1)(q-1)/f\) is even,
the exponent parity is unchanged.

Both individual rational lower/upper norm valuations
are multiples of \(f\); thus an even parent cannot
give a shared odd **rational** valuation. If
\(f\equiv2\pmod4\), the rational upper-minus-lower
valuation is \(2\pmod4\) exactly when the ratio exponent
is odd. The ratio is then negative exactly if also
\(p\equiv1\pmod4\). This is about the two rational
conductor norms, not the two differently conjugated
quadratic branch comparisons in #719. For \(f\) divisible
by 4, a rational difference of \(2\pmod4\) is impossible
but does not determine the ratio; the quotient by \(f\)
still matters.

## 5. Global fold under the square hypothesis

One need not evaluate any even-parent Hasse ratios
individually under a putative global square. Write
\(W=\prod_{z\ne1}A(z)\). For odd prime-square degree
\(W/\operatorname{disc}(F_n)\) is a rational square,
and \(q\nmid W\): modulo \(q\), the cleared harmonic
polynomial is a unit times the monomial \(X^{q^2}\).
Assume \(W\) square and let
\(M=\sqrt{W/2^{v_2(W)}}\), the positive odd integer
square root. Write \(\nu_p=v_p(W)\), \(f_p=\operatorname{ord}_q(p)\)
and \(\rho_p=\operatorname{Hasse}(T_b)/\operatorname{Hasse}(T_a)\).
All \(\nu_p\) are even and multiples of \(f_p\).
Define \(\chi_4(t)=(-1)^{(t-1)/2}\) for odd integers.
Then \(M\equiv \sigma\pmod q\) for a unique sign
\(\sigma\) and
\[
 \boxed{\displaystyle
 \prod_{p\ \mathrm{odd},\ p\ne q}\rho_p
 = \sigma\,\chi_4(M)
   \prod_{p\ \mathrm{odd},\ p\ne q,\ f_p\ \mathrm{odd}}
           \rho_p\,\chi_4(p)^{\nu_p/2}.}
\]
Only primes dividing \(W\) may contribute; unmarked
finite places are unimodular for the two forms.

For an odd \(f_p\), \(f_p\mid\nu_p/2\), so
\(p^{\nu_p/2}\equiv1\pmod q\).
For even \(f_p\), \(p^{f_p/2}\equiv-1\pmod q\);
then \(p^{\nu_p/2}\equiv(-1)^{\nu_p/f_p}\pmod q\).
Multiplying gives \(\sigma\) directly from \(M\bmod q\).
For even \(f_p\), the preceding local formula reads
\(\rho_p=(-1)^{\nu_p/f_p}\chi_4(p)^{\nu_p/2}\),
since \((-1)^{(p^{f_p/2}+1)/2}=-\chi_4(p)^{f_p/2}\).
Multiplying those formulas, and then reinstating the
odd-parent contributions, gives the displayed identity
by multiplicativity of \(\chi_4\). Thus the entire
even-parent sector is removed from the global **ratio**
test by reading \(M\bmod 4q\); the modified odd-parent
product is the sole undetermined local product in this
ratio, not in the two individual Hasse products.

## 6. The remaining odd-parent product in inverse-pair coordinates

At an odd-parent place, every full residue orbit has odd
size \(g\) (either \(f\) or \(fq\)). Inversion pairs distinct
orbits in the same conductor: an odd-order Frobenius
group cannot contain inversion. Choose a representative
\(z_i\) on one side, denote the two depths by \(a_i,b_i\),
and write \(d_i=a_i-b_i\). Let \(\chi_i\) be the
quadratic character of the degree-\(g_i\) residue field.
For any locally even total valuation \(\nu_p\) one has
\[
 \boxed{\displaystyle
  \rho_p\,\chi_4(p)^{\nu_p/2}
   =\chi_p(-1)^{\frac12\sum_i g_i d_i}
        \prod_{i:\ d_i\ \mathrm{odd}}\chi_i(1-z_i).}
\]
Here the exponent is an integer: \(\nu_p=\sum_i
g_i(a_i+b_i)\). The proof starts with the exact twist
ratio from Section 3. The partner marker satisfies
\(\chi_i(1-z_i^{-1})=\chi_p(-1)\chi_i(1-z_i)\),
since \(z_i\) has odd order and \(g_i\) is odd.
The total marker is therefore
\(\chi_p(-1)^{\sum b_i}\prod_{d_i\text{ odd}}\chi_i(1-z_i)\).
After multiplying by \(\chi_4(p)^{\nu_p/2}\) its sign
exponent becomes \(\frac12\sum g_i d_i\pmod2\).
Reversing any chosen representative changes this parity
by \(d_i\bmod2\), precisely the change in its angular
marker, so no orientation convention is required.

This isolates two different cancellation channels in the
**same** residual global product:
- An even gap contributes a factor \(\chi_p(-1)\) just
  when \(d_i\equiv2\pmod4\); it carries no angular factor.
- An odd gap contributes the actual angular marker
  \(\chi_i(1-z_i)\), as well as its weighted share of
  the half-sum. The total number of odd gaps is even
  under local square valuation. More precisely the parity
  of the number of odd gaps **in each conductor separately**
  equals the valuation parity of that conductor norm,
  since all the \(g_i\) are odd.
  Shared odd rational valuations thus force an odd number
  of angular markers in each layer; they cannot be
  absorbed into the even-gap-only contribution.

In the minimal shared-odd configuration there is one
odd-gap pair in each conductor, so their contribution is
the product of two angular markers times
\(\chi_p(-1)^{(g_1d_1+g_2d_2)/2}\), independently of
any even-gap signs. This is an identity, not an
exclusion of simultaneous cancellation. In seven
synthetic split controls at \((q,p)=(5,151)\), keep depths
\((1,0)\) once in each conductor and \((2,0)\) on an
additional upper pair, with determinant locally square.
Changing the upper odd pair changes the ratio through
both signs, so the mere list of these depth patterns
cannot decide it. The actual constant-one polynomial is
not changed or represented by those synthetic controls.

## What remains

The reductions compute both local signs and simplify their
global ratio, without resolving integer squareclasses globally. In particular, odd
parent-degree overlap at an actual prescribed Q3 prime
square can still cancel a rational odd valuation, and
the Newton products do not themselves force an odd
private valuation. The even-parent formula cannot be
used as a proof that the ratio is always +1 under the
square hypothesis. The derivative-preserving horizontal
and vertical controls have locally square determinants
and variable sign pairs, so the gates alone do not
determine the pair. What is required next is a constraint
on the actual constant-one parent endpoint units and
their prime supports, rather than another fixed signature
criterion. The ramified place \(p=q\) and the dyadic
place are not included here.

## Verification

Replay `python3 Yamamura/Research/check_parent_newton_hasse.py`
(Python 3.12.16, SymPy 1.14.0), then
`python3 -m unittest discover -s tests` and
`python3 scripts/verify.py`. The independent control
forms full residue trace Grams, diagonalizes them, and
uses every pairwise Hilbert symbol. It checks 104
synthetic arbitrary-depth controls over seven relative
regimes, 84 additional conditional global square-model folds,
seven synthetic mixed-channel rows, nine actual constant-one rows, and five old
derivative-preserving shifted rows (not the target).
At actual \(25,p=31\) the two contacts give the signed
pair (+,−) and a nonsquare normalized determinant unit.
For the fourteen numerical actual-or-shifted
rows the coefficient circuit over
\(\mathbf Z/p^{70}[X]/\Phi_{q^2}\), including the
truncated two-jet interface, is independently compared
with the product at every lifted parent. The parent-only
algorithm then rebuilds the answers without adjoining
any upper roots. Lean checks the strict-boundary unique
minimal-weight subset, the odd relative trace parity,
the pair-product/total-twist simplification, and the
rational difference-2-mod-4 equivalence. The unramified
trace and Hilbert-symbol links are the written proof above.

## Inverse-ideal follow-up

[Peeling the inverse common ideal](inverse-primitive-ideal.md)
makes the last ratio unconditional. The even-depth common
part is the square of a half-dimension real ideal index,
and the remaining primitive norm has the same rational
squareclass as the original. The real Horner step and
the two generator-recovery equations are kernel checked.
