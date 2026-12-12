# Odd-square fibres cannot hide all angular evidence

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7655625330).
Exploration for the fixed target. Related to the joint obstruction #719,
short-band Cauchy rows #554, finite collision cuts #817, composite angular
projection #821, and the separate locally square anchors #822/#824.

**Uniform claim.** For every odd square \(n=s^2>1\) and every odd \(p\nmid s\),
send the lower odd-depth contact profile to the upper algebra along
\(X\mapsto X^s\). The stationary contacts of the actual harmonic polynomial
cannot fill any nonidentity fibre of that map. Consequently the merged
parity profile is nonempty whenever either original profile is nonempty,
even when the two norms cancel rationally at \(p\). This is a theorem about
*all angular probes*, not a claim that cyclotomic-unit probes or the rational
norm necessarily detect the survivor.

The new exact anchor is \(n=3579^2\), in strict Q3. At \(p=19\) the lower and
upper norms each have depth one, the rational unit is a square, and one
coherent cyclotomic probe also cancels; the merged profile still has 3578 odd
roots. At \(p=937\) the same order-9 angular word is supplied by a *single*
depth-one contact in the full stationary norm, giving a genuine rational
witness. A separate nonsquare unit occurs at 7.

## 1. One actual upper algebra

Put \(A=L_nF_n\), and set
\[
G(X)=\frac{X^s-1}{X-1},\quad
R(X)=\frac{X^{s^2}-1}{X^s-1}=G(X^s),\quad B(X)=A(X)A(X^s).
\]
There is no zero of \(F_n\) on the complex unit circle. Indeed
\[
(1-z)F_n(z)=1-\sum_{j=2}^n \frac{z^j}{j(j-1)}-\frac{z^{n+1}}{n};
\]
the positive weights sum to one. Equality implies \(z^2=z^3=1\), but
\(F_n(1)>0\). The stationary norms are nonzero without invoking irreducibility.

The derivative of \(F_n=1+\sum_{j=1}^n X^j/j\) is \(GR\).
Since \(n=s^2\equiv1\pmod8\), its discriminant equals
\(n L_n^{1-n}\operatorname{Res}(G,A)\operatorname{Res}(R,A)\);
the prefactor is a rational square. Every root of \(G\) has exactly
\(s\) lifts among the roots of \(R\), so
\[
\operatorname{Res}(R,B)=\operatorname{Res}(R,A)\operatorname{Res}(G,A)^s
\]
has the same rational squareclass. This identity is not a nonsquare criterion
on its own.

For \(p\nmid s\) the roots lift uniquely as Teichmüller roots in
unramified extensions. Let \(P_L,P_U\) be the monic squarefree products of
lower and upper roots at which the actual \(A\) has odd depth. They are
defined over \(\mathbb F_p\) by Frobenius invariance. The merged profile is
the squarefree parity part of \(P_U(X)P_L(X^s)\): delete both copies
of every shared root. This is exactly the odd-depth profile of \(B\) in
the upper algebra. Its **degree parity** is the full rational valuation
parity, but an even positive degree is compatible with a local square.

The rational transfer also has exact conductor routing. For a lower root
of order \(d>1\) dividing \(s\), let
\[
 e_*(d)=d\prod_{q\mid d}q^{v_q(s)}.
\]
The possible upper orders are \(e_*(d)c\), with \(c\mid s\) and
\((c,d)=1\). Prime by prime, taking the \(s\)-th power subtracts
\(v_q(s)\) from a positive \(q\)-exponent in the image; a missing prime
in the image permits any upper exponent at most \(v_q(s)\).
On primitive roots of any one such order the reduction map of unit
groups is surjective, and the fibre size is
\(\prod_{q\mid d}q^{v_q(s)}\varphi(c)\).
It is odd exactly at \(c=1\). In particular, writing \(W_e\) for
the stationary norm of order \(e\), the virtual norm of \(B\) in
conductor \(e_*(d)\) has squareclass \(W_{e_*(d)}W_d\), while at
\(e_*(d)c\) with \(c>1\) its class is just \(W_{e_*(d)c}\).
This routes each lower rational parity to precisely one upper packet,
without assuming no collisions inside that packet.

## 2. An actual harmonic polynomial never fills a lower fibre

Fix \(x\ne1,\ x^s=1\) over \(\overline{\mathbb F}_p\), \(p\nmid s\).

**Below degree.** For \(p\le n\), take \(P=p^a\le n<pP\).
After scaling \(F_n\) by \(P\), reduction retains exactly the denominators
with \(v_p(j)=a\), giving \(H_b(X^{p^a})\), where
\(H_b(T)=\sum_{i=1}^b T^i/i\) and \(b=\lfloor n/P\rfloor\).
If \(p\le s\) then \(b<p\le s\); if \(p>s\) then \(P>s\) and \(b<s\)
as well. The nonzero polynomial \(H_b\) has degree \(b<s\), and
Frobenius is bijective on the algebraic closure. Thus fewer than \(s\)
distinct roots exist in total; not all the \(s\) distinct lifts can be contacts.

**Above degree.** For \(p>n\) all original denominators are units.
If \(F_n\) vanished at every lift, \(T^s-x\) would divide its reduction.
The nonconstant remainder coefficients give
\[
0=\sum_{j=0}^{s-1}\frac{x^j}{r+sj}\qquad(1\le r\le s-1).
\]
The numerator of this rational function in \(r\) has degree at most
\(s-2\), since its coefficient of degree \(s-1\) is
\(\sum_{j=0}^{s-1}x^j=0\). It has \(s-1\) distinct regular zeros,
so would be identically zero. But the simple poles at \(-sj\)
are distinct and have nonzero residues \(x^j\). Contradiction.
No generic nonvanishing of pairwise harmonic resultants is assumed.

For any odd-depth lower root, at least one of its lifts is not even
singular for \(A\), hence has odd depth for \(B\). The fibres over
distinct lower roots are disjoint. If the lower profile is empty,
the merged profile is just the upper one. Below degree,
\(\deg P_{\rm merged}\ge s\deg P_L-b\), since all upper odd contacts
together have cardinality at most \(b\).

For nonempty merged profile, the quadratic character of multiplication
by a probe on the local upper quotient is nontrivial: choose one
irreducible factor of the parity polynomial, a nonsquare there, and 1
at every other residue factor by polynomial CRT. Finite-field norms
preserve quadratic characters. The probe need not be a global unit;
this disproves *complete* cancellation of all probes, not the sufficiency
of any fixed probe list. If only a depth gap of two is present with all
depths even, odd-depth probes can still be silent.

A probe \(u\) upstairs is compatible with its lower norm
\(\operatorname{Res}_T(T^s-X,u(T))\). For \(U_b=(1-T^b)/(1-T)\) and
\(\gcd(b,s)=1\), the lower norm is \(U_b(X)\), by multiplication over
the fibre and permutation of its \(b\)-th powers. For \(u=T-t\)
the lower probe is \(X-t^s\). Thus the merge tracks actual compatible
angular comparisons, not just the count.

## 3. Exact angular computation across collisions, without factoring

Let \(M=\mathbb Z[X]/(f,A_0)\) be finite, \(f\) monic, with positive
Smith orders \(m_1\mid\cdots\mid m_h\), \(m_0=1\). One uses \((R,B)\)
or a selected packet. Let \(V\) be the integral matrix of \(X\) in
Smith coordinates. For \(r_j=m_j/m_{j-1}\), discard all prime-power
factors supported on a chosen excluded integer or 2 by repeated
gcd division, still calling the remainder \(r_j\). Let \(C_j\) be
the characteristic polynomial of \(V_{j:h,j:h}\) modulo \(r_j\).
For any probe \(u\) that is a unit on the retained part, its permutation
sign is exactly
\[
 \prod_{j:r_j>1}\left(\frac{\operatorname{Res}(C_j,u)}{r_j}\right).
\]
No factorization, contact isolation or splitting hypothesis is needed.

On the odd \(p\)-primary group filter by powers of \(p\). The active
cyclic factors are exactly the tail above the filtration level,
and its action is the tail modulo \(p\). Tail \(j:h\) occurs
\(v_p(m_j/m_{j-1})\) times. Sign multiplies across an odd-group
extension: fibre maps differ from the subgroup action only by a
translation of sign 1, and base and fibre sizes are odd. The sign
on a vector space over \(\mathbb F_p\) is the character of its
determinant: transvections are translations on fibres; one-coordinate
scaling has the character of that scalar, as seen on the cycle of
nonzero field elements. These operations generate the linear group.

Smith coordinates satisfy \(m_i\mid m_kV_{ik}\). Consequently
\(V_{ik}\equiv0\bmod r_j\) for \(i\ge j>k\), and the tail of
\(u(V)\) is \(u(V_{j:h,j:h})\bmod r_j\). Its determinant is the
monic resultant above. Legendre factors recombine as Jacobi symbols.
A probe may be a nonunit at **excluded** primes.
In unramified cyclotomic cases the product \(\prod_j C_j^{v_p(r_j)}\)
modulo squares is the actual parity profile: each root occurs on as
many levels as its depth, with all its Frobenius conjugates.

The second-largest Smith order detects the primes with geometric
corank at least two in an unramified packet. Remove cross-packet
support using the other largest Smith orders (or their norms).
A nontrivial sign on this private support forces an odd rational
valuation, since all retained contacts are single split roots.
At \(n=25,d=5\) the orders begin \(1,1,31\), the cross cut is one,
and \(p=31\) hits both 2 and 4 at depth one. The collision sign
of \(U_2\) is -1 while its whole sign is +1, so the private sign is -1.
At \(13225,p=11,d=5\), depths 1 and 2 give parity polynomial \(T-3\)
despite geometric corank two. At \(13689,p=11,d=3\), the depth-one
quadratic contact has even rational valuation but \(X+3\) detects it.

The implementation reduces the probe modulo monic \(C_j\)
before taking the resultant. This is cheaper and avoids an orientation
error in degree-asymmetric signed subresultants; the regression at
\(13225,p=11,d=5,b=4\) is in the replay. Full transformed Smith
calculations may be large; no uniform resource bound is asserted.

## 4. A dual Jacobi test on disjoint support

For a positive integer \(t\equiv0\bmod4s\) satisfying
\(\gcd(R(t),\operatorname{Res}(R,B))=1\), there is an exact identity:
\[
 \operatorname{sign}(X-t\mid
       \text{odd part of }\mathbb Z[X]/(R,B))
 =\left(\frac{A(t)A(t^s)}{R(t)}\right).
\]
Apply Hilbert reciprocity in each cyclotomic factor field of \(R\)
to \((B(\zeta),\zeta-t)\). At odd stationary places the sign is the
depth-weighted unit character from Section 3. At any prime dividing
\(R(t)\) there is exactly one residue-degree-one place where \(\zeta=t\)
modulo that prime, since \(R\) has no repeated residue roots for
\(p\nmid s\). The probe has depth \(v_p(R(t))\) there and \(B\) has
residue \(A(t)A(t^s)\). This accounts for the right-hand symbol.
At odd primes dividing \(s\), the probe reduces to the odd-order
residue of \(\zeta\), a square unit. At 2 the probe agrees with a
Teichmüller root modulo 4, and \(B\) is a unit because the largest
dyadic denominator gives a unique leading monomial in \(A\bmod2\).
A unit congruent to 1 modulo 4 in an unramified dyadic field defines
a trivial or unramified quadratic extension, whose norm map contains
all units. The dyadic symbol is 1, and archimedean places are complex.

Thus the lower and upper linear probes have the **same** dual support,
given by \(R(t)\); only two harmonic evaluations appear. At the square
site in Section 5, choose \(t=8\bmod19\), \(t=0\) modulo all other
stationary primes and modulo \(4s\) by CRT. The right side is then -1,
so a prime off the stationary support has odd depth in \(R(t)\)
and the harmonic product is a nonresidue there. This is **not** an odd
valuation prime of the discriminant. It gives an explicit dual target
for a future selector, which must still link back to the rational norm.

## 5. Actual cancellation at 19 but not at 937

For \(s=3579\), \(n=12809241\), the leading digit at 19 is 5.
The gcd of \(H_5\) with \(X^n-1\) is exactly \((X-7)(X-17)\),
with orders 3 and 9. Both depths are 1, divided digits 4 and 18.
The other-root norm is 18 modulo 19, so the full leading unit is 4
and the rational squareclass is trivial at 19, including all factors.
Now \(17^{3579}=7\bmod19\), so the merged odd profile is
\((X^{3579}-7)/(X-17)\), of degree 3578 and value 3 at \(X=8\),
a nonresidue. The coherent \(U_2\) probe across both packets is +1;
\(U_4\) gives -1.

At 937 the leading digit is 14 and the complete gcd with \(X^n-1\)
is \(X-72\), with root of order 9 and divided digit 820. Its only
contact has depth one, proving an odd rational discriminant valuation.
The order-9 word on \(U_1,U_4,U_7\) is \((+,-,+)\) at both 19 and
937. They cancel in the packet's angular sum, but the 937 contact
does not cancel in the full rational norm. The optional complete
split census through \(10^6\) tests 13,063 primes, with exactly these
two contacts; no uniqueness outside this range is asserted.
Independently the full stationary unit is 6 at 7 with no contacts.

## Verification and remaining obligation

From repository root:
~~~sh
python3 Yamamura/Research/check_stationary_module_angular.py --census
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~

Python 3.12.16/SymPy 1.14.0 exact arithmetic. Independent controls
check 504 permutations, 192 dense prefix comparisons, 45 above-degree
geometric fibre gcds and eight dual Jacobi identities. The local checks
include repeated, nonsplit and ramified cases.
Lean 4.36 proves the zero-sum Cauchy no-kernel lemma and its square
harmonic row specialization, the below-degree band bound, the odd block
sign, the equal-size fibre norm identity, Smith block divisibility,
and the parity-survivor step. It checks selected anchor arithmetic.
The cyclotomic assembly, Smith sign assembly and Hilbert-symbol
identity are written proofs, not Lean endpoint results.

The result rules out total cancellation **in the merged angular profile
given at least one odd geometric depth**. It does not prove that such
a depth exists for every prescribed degree, and a surviving profile can
have even degree (as at 19). The first rational obligation is to use
actual coefficients to force odd *degree* of a merged profile at some
prime, or a local nonsquare unit if all such degrees are even. Arbitrary
probe nonvanishing and the dual Jacobi identity alone do not imply
rational nonsquareness. No Target, Result, status, graph, workflow or
verifier changes; no merge.
