# Exterior norm cut for both prime-square conductors

Parent: #1 (target, exploration). Dependencies: #660 (tame reduction/order
capacity), #670 (reciprocal support), #665 (rough-root upper masking).
The endpoint and active route are unchanged. The new argument treats odd
Frobenius orders and does not require roughness, a density statement, or a
fixed auxiliary-prime bank.

## Exact obstruction

Let \(n=q^2\) with \(q\) odd prime and \(p\ne q\) a prime at most \(n\). Put
\(P=p^a\le n<pP\), \(b=\lfloor n/P\rfloor\), so \(1\le b<p\). Write
\[
 h_b(X)=\sum_{j=1}^b X^{j-1}/j,\quad m=b-1,\quad
 B_b(X)=\operatorname{lcm}(1,\dots,b)\,h_b(X),\quad
 A=[X^m]B_b.
\]
By reducing the terms of maximal denominator valuation, \(p^aF_n\) is
\((Xh_b(X))^P\) modulo \(p\). Nonidentity tame singular roots therefore
satisfy \(h_b(x)=0\). A tame factor has valuation zero in the actual integral
resultant iff its normalized values are all nonzero modulo \(p\);
\(\operatorname{lcm}(1,\ldots,n)/p^a\) is a \(p\)-unit.

For \(d=q\) or \(q^2\), a primitive \(d\)-th singular root has an entire
orbit of length \(f=\operatorname{ord}_d(p)\) among the \(m\) roots. In
particular \(f\le m\). In fact \(b<q\): if \(p<q\), then \(b<p\), and if
\(p>q\), then \(a=1\) and \(bp\le q^2\). Thus an order jump modulo \(q^2\)
is impossible in a singular orbit. When \(p\not\equiv1\bmod q\),
\(p-1\) is a unit modulo \(d\). Multiplying the geometric exponent sum by
\(p-1\) shows that the product of the \(f\) orbit roots is exactly 1.
The same holds for a disjoint union of those orbits. When \(f\) is even,
inversion is present within its orbit, by cyclicity modulo the odd prime
power \(d\), and a size-two subset already has product 1. The argument
for the full orbit includes odd \(f\) where inversion is absent.

Let \(C\) be the standard companion matrix of \(B_b/A\), with possible
denominators in its last column only. For \(2\le j\le m\), set
\[
 E_{b,j}=\det\left((I-\bigwedge^j C)\,\operatorname{diag}(c_S)\right),
 \quad c_S=
 \begin{cases} A&\text{if }m\in S,\\1&\text{otherwise.}\end{cases}
\]
Every column of the exterior matrix comes from a wedge of the corresponding
columns of \(C\). Hence this matrix is integral; its determinant is
\[
 E_{b,j}=A^{\binom{m-1}{j-1}}\prod_{|S|=j}(1-\prod_{i\in S}\beta_i)
\]
for the roots \(\beta_i\) of \(B_b\), listed with multiplicity. This identity
works in positive characteristic when \(A\) is a unit, by triangularizing
the companion matrix over an algebraic closure, not by assuming separability
of \(h_b\). Every subset formed from distinct orbit roots appears among
the eigenvalues. Thus \(p\mid E_{b,f}\), and \(p\mid E_{b,2}\) if \(f\) is even.
If there are \(k\) disjoint such orbits of the same order, then
\(p\mid E_{b,jf}\) for every \(1\le j\le k\), independently of their depths.

All these determinants are nonzero over the integers. Indeed, if
\(h_b(z)=0\), the identity for \((1-z)h_b(z)\) gives
\[
 1=\sum_{j=1}^{b-1}(1/j-1/(j+1))z^j+z^b/b.
\]
For \(|z|<1\) the right-hand side has modulus less than 1. For \(|z|=1\),
equality in the triangle inequality forces \(z=1\) from the first positive
coefficient, and \(h_b(1)>0\). Thus every root has modulus \(>1\). The
product of all moduli is \(b\) by the constant and leading coefficients;
all nonempty subset products of moduli lie in \((1,b]\).

## Consequences for an arbitrary prescribed degree

1. **No primitive upper singularity throughout a growing band, for every
   prime root.** For \(r=\binom{m-1}{j-1}\), \(N=\binom mj\),
   \[
     1\le |E_{b,j}|\le A^r(b+1)^N,\qquad
     \log_2|E_{b,j}|\le 2^{b-1} b(b+1)/2.
   \]
   Here \(A\le b!\le 2^{b(b-1)/2}\) and \(b+1\le2^b\). In particular if
   \(p\ge 2^{2^{2b}}\), no nonsplit orbit occurs at either actual conductor.
   For even \(f\), one may use the much smaller \(E_{b,2}\). For any fixed
   \(j\), using \(A\le b^b\) and \(r=(j/m)N\) gives
   \(\log|E_{b,j}|=O_j(b^j\log b)\). This admits a wider range for each
   fixed residue order, including order three.
2. A split upper orbit would require \(p\equiv1\bmod q^2\), impossible
   below degree. Hence in the entire region above, the upper packet is a
   unit. The lower packet is a unit except possibly at split primes
   \(p\equiv1\bmod q\). For example this applies for all sufficiently large
   \(n=q^2\) simultaneously at every \(n/(B+1)<p<n\) with
   \(B=\lfloor\tfrac14\log_2\log_2 n\rfloor\): here \(a=1\) and \(p>\sqrt n\),
   so \(\log_2 p>\tfrac12\log_2 n\ge 2^{2B}\).
   This is a unit/exclusion result, not merely an even-valuation claim.
3. **Exact bands 1 through 8, without a degree bound.** When \(b=1,2\),
   degree excludes nonsplit orbits. For \(3\le b\le8\) factor the relevant
   nonzero \(E_{b,j}\). For each candidate \(p>b\) and \(2\le f<b\), the
   prime root \(q\) must divide \(p^{f/2}+1\) if \(f\) is even or
   \(\Phi_f(p)\) if \(f\) is odd, since it has exact order \(f\) modulo
   \(q\). Factoring those specific integers is complete, checked by
   multiplication and recursive Lucas primality certificates. After
   testing the actual band (allowing every exponent \(a\ge1\)), only
   \((b,f,p,q,a)=(7,3,19001,379,1)\) survives. A direct gcd with
   \(X^{q^2}-1\) has no nonidentity roots at all. Thus the conclusion in
   item 2 holds unconditionally in these bands. This is not a scan of
   prime roots up to a bound; all possible nonsplit rows reduce to
   prime divisors of the fixed nonzero exterior determinants.

Consequently any odd total depth among the split order-\(q\) roots in
these bands is automatically a private full-discriminant witness:
the order-\(q^2\) factor supplies no valuation to cancel it. Conversely,
there need not be a proposed nonsplit witness in any such band, even
if the residue order is odd. These restrictions alone say nothing about
nonsquare units at nonsingular primes.

## Sharpness control and replay

There are actual strict-Q3 prime squares with **no valuation support at
all in bands 1--8**, even allowing split primes: for \(q=7,29,41\) a literal
normalized-polynomial replay checks all 14, 131 and 232 eligible tame
primes respectively, including all powers \(p^a\) defining their bands.
Thus even the remaining split-lower selector restricted to these eight
bands is false. This does not exclude nonsquare units there.

There are also two independent private odd-valuation certificates at
\(n=461^2\), complementing #682's square-unit example at \(p=463\).
At \(p=41491\) (band 5) and \(p=99577\) (band 2) the exact
lower/upper support degrees are \((1,0)\) in both cases. Lifting the
lower root of order 461 and summing the actual harmonic input gives
the values of \(pF_nmod p^2\) as \(7053p,98294p\), respectively.

The prime-square hypothesis cannot simply be omitted from the exact
small-band elimination. For the actual strict-Q3 odd square
\(n=60099^2=3611889801\) at \(p=29\), \(a=6\), \(b=6\), the exact
nonidentity stationary gcd is \(X^3+21X^2+26X+28\).
It is irreducible, has order \(871=13\cdot67\), and inversion is not in
the Frobenius orbit of size 3. Its roots have product 1, so the
divisor \(29\mid E_{6,3}\) is needed in this sector. In the mod-\(29^2\)
algebra lifting the cubic, the lifted root has coordinates
\(464+146X+754X^2\); independent term reindexing gives
\(p^a F_n\equiv551+203X+29X^2\bmod 29^2\). Thus the unique
singular factor has depth one, contributes 3 to the full discriminant
valuation modulo 2, and gives an actual nonsquare witness. The removed
normalizing square factors do not affect the parity at an odd-square
degree.

Replay:
- `python3 Yamamura/Research/check_tame_exterior_norm_cut.py`
- `lake exe cache get && python3 -m unittest discover -s tests && python3 scripts/verify.py`

The Python calculation uses exact FLINT matrices and polynomial quotients.
It verifies the finite exceptional divisors, including the odd-order
positive control, and independently checks 30,314 small prime-square
rows as a sanity panel (not the basis of the uniform claim). Lean
checks the geometric exponent sum, orbit product, arithmetic
below-degree exclusion, positive subset-product bridge and explicit
control arithmetic. The companion and cyclotomic connections are
written proofs, not claims of full Lean formalization.

**First open goal.** Construct a degree-dependent split-lower or other
private witness from a genuinely movable band, or prove a full
nonsquare-unit condition. The explicit deserts show one cannot claim
that a split valuation always exists in the first eight bands.
