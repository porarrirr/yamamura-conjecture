# Both tame two-contact Hasse products directly from scalar resultant coefficients

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7652921861).
This is a different direct formula for the tame corank-two stratum
in [#774](https://github.com/porarrirr/yamamura-conjecture/pull/774)
and [#791](https://github.com/porarrirr/yamamura-conjecture/pull/791).
No near-full Gram minor is needed. The formula still does not
exclude simultaneous old signs for every actual degree.

Let $n$ be an odd square, $G=(X^n-1)/(X-1)$, and $A=L_nF_n$.
Use the actual trace forms with weights $A$ and $(1-X)A$ as in #791
(equivalently the two forms of #693 after square scaling).
Write
$$
 W+T J(B)+T^2 Q(B)=\prod_{G(z)=0}(A(z)+TB(z))\pmod{T^3}.
$$
Let $p\nmid2n$ be a corank-two collision prime, i.e. there are
exactly two distinct geometric vanishing roots $x,y$, which can
be split or an irreducible quadratic pair. Suppose the full
determinant is locally square there.

## Two linear jets determine the common depth carrier

In an unramified splitting completion let $a=A(x)$, $b=A(y)$,
and $R$ be the unit product of the regular weights. Put
$t=\min(v_p(a),v_p(b))$. After dividing by $p^t$, every first
coefficient term which retains both $a$ and $b$ vanishes modulo $p$.
The remaining first jets satisfy
$$
 J(1)\equiv R(a+b),\qquad J(X)\equiv R(xb+ya)
                         \pmod{p^{t+1}}.
$$
Since $x-y$ is a unit, the two-by-two Vandermonde matrix is
invertible in the common residue field. The two first jets
therefore **cannot both lose the minimum depth**:
$$
 t=\min(v_p(J(1)),v_p(J(X))).
$$
The argument does not need the roots to lie in $\mathbf F_p$.
The same depth orders occur for the second trace form, since
multiplication by $1-X$ is unit at each critical root.

Define the odd tame exact-corank-two modulus without factoring:
start with $C=\gcd(W,J(1))$ and remove every prime power supported
on $2nQ(1)$, obtaining $C_2$. Indeed at least two vanishing roots
make $J(1)$ zero, exactly two make $Q(1)$ a unit, and three or more
make $Q(1)$ zero. Let
$$
                        M=\gcd(C_2,J(X)).
$$
At every prime of $C_2$, its valuation in $M$ is exactly $t$.
In particular it selects the odd-depth parity even at places
where one first coefficient cancels.

## The quadratic coefficient gives the actual trace correction

Modulo $p$ only the omitted pair of contacts survives in each
second coefficient. Let
$$
       R_2=Q(1),\quad X_2=Q(X),\quad K_2=Q(1-X).
$$
Their residues are respectively $R$, $Rxy$, and $R(1-x)(1-y)$.
Thus the following integer represents the discriminant of the
contact factor up to a unit square:
$$
 \mathcal D=(R_2+X_2-K_2)^2-4R_2X_2
                  \equiv R^2(x-y)^2\pmod p .
$$
In particular $\chi_p(\mathcal D)$ is +1 for a split pair
and -1 for a quadratic pair. The discriminant character of the
whole unweighted trace is +1: the stationary root polynomial
has discriminant $n^{n-2}$ for odd square $n$. Consequently the
unweighted regular trace block has the same character as the
unweighted contact trace block, namely $\chi_p(\mathcal D)$.
The regular weighted determinant character of the first form is
therefore $\chi_p(R_2\mathcal D)$.

For the second weight, the factor from $1-X$ on the regular
block is the inverse of its factor on the contact block times
$\prod_{G(z)=0}(1-z)=n$. Since $n$ is a square,
its character is the same as the character of the contact factor.
Thus the regular weighted determinant character of the second
form is $\chi_p(K_2\mathcal D)$.

Local squareness forces the two geometric depths to have the
same parity. If both are even, all pivots can be made units by
square scaling and both signs are +1. If both are odd, there are
exactly two odd-depth pivots in the complete trace form. The
odd-prime Hilbert formula gives $\epsilon=\chi_p(-1)$ times the
character of the product of the odd pivot units. Local squareness
makes this character equal to the regular determinant character
in each form. Thus the complete ordered pair over $C_2$ is
$$
 \left(
  \left(\frac{-R_2\mathcal D}{M}\right),
  \left(\frac{-K_2\mathcal D}{M}\right)
 \right),
$$
where both symbols are ordinary Jacobi symbols. The pair is
evaluated on exactly the tame corank-two sector. Higher ranks,
primes dividing $n$, and primes with nonsquare determinant
must not be silently included.

## An exact integral norm identity for the same word

Write $J=J(1)$, $H=J(X)$, and $s_2=R_2+X_2-K_2$. In
characteristic zero the following quotient is an **integer**:
$$
 \mathcal N=\frac{R_2 H^2-s_2 HJ+X_2 J^2}{W}.
$$
To see this without dividing local valuations, index all critical
roots $x_i$ with weights $a_i$. Write
$S_j=\sum_i x_i^j/a_i$, so $J=WS_0,H=WS_1$.
The expanded quotient is
$$
 \sum_{i<j}\ \sum_{k\ne i,\;\ell\ne j}
       (x_k-x_i)(x_\ell-x_j)\frac{W^2}{a_i a_j a_k a_\ell}.
$$
Every coefficient denominator cancels integrally since no index
in a term occurs more than twice. The quotient is a rational
algebraic integer. At any tame corank-two prime it reduces to
$-\mathcal D$: for a nonzero residue term both contact indices
must occur twice, so they must be exactly $i,j$ and $k=j,\ell=i$.
The remaining factor is the square of the regular product.
Thus $v_p(R_2H^2-s_2HJ+X_2J^2)=v_p(W)$ at all these primes,
irrespective of which first jet cancels. This strengthens the
leading two-slot identity by keeping all terms of the full packet.

Completing the square gives the exact global relation
$$
          (2R_2H-s_2J)^2-\mathcal D J^2=4R_2 W\mathcal N .
$$
Under a global square hypothesis its right-hand squareclass is
$R_2\mathcal N$; at a corank-two place this reduces to
$-R_2\mathcal D$, the first Jacobi numerator. The identity does
not itself force a Jacobi sign at that place; it gives an
actual integral link for further global work rather than treating
the contact coefficients as independent arbitrary units.

## Checks

A literal integer characteristic-pencil check at actual $n=25$ verifies the quotient and its residue at $31$; the discriminant there is not locally square, so it is not included in the sign-pair formula. The executable also performs short exact $p^2$ Hensel folds for the
two contacts and computes the regular resultant independently.
It checks the two characters also from the determinant of the
order-two contact trace Gram. Cases:

- $n=2025$ at $p=17,19,151$ give $(+,-),(+,+),(-,-)$, respectively,
  as in #774 outside the hard quartile.
- Actual strict Q3 $n=1315485^2$ at $p=811$: two split contacts,
  angular unit 308, pair $(-,+)$.
- Actual strict Q3 $n=9^{322}$ at $p=17$: a nonsplit quadratic
  contact, angular unit 9, pair $(+,-)$.
- Split and nonsplit finite-field controls where $J(1)$ alone
  vanishes after division by the minimum depth but $J(X)$ does not.

The sparse Hensel check needs only the two leading valuation bands,
so even the 1,021-bit degree needs no full degree-sized polynomial.
Lean checks the two-jet Vandermonde and the two contact identities.
The trace, CRT saturation and Hasse arguments are written proofs.

    python3 Yamamura/Research/check_two_contact_direct_resultant.py
    python3 scripts/verify.py

The next obstacle is an actual global constraint on the resulting
two Jacobi symbols or on the higher-rank remainder. Exact real Q3
examples already realize both possible opposite local sign orders,
so a forbidden-local-pair assertion would be false.


## Follow-up: actual strict-Q3 dyadic direct word

Write $M_2=2^{\lfloor\log_2 n\rfloor}$ and $\lambda=L_n/M_2$,
an odd integer. For the actual cleared weights the following
direct word is uniform modulo 8 at every odd-square strict-Q3 degree:
$$
 (J(1),J(X),R_2,X_2,K_2,s_2,\mathcal D,\mathcal N)
   \equiv(7\lambda,3\lambda,5,1,0,6,0,0)\pmod8.
$$
Here $s_2=R_2+X_2-K_2$. In particular $v_2(J(X)-J(1))=2$.
This is dyadic input on the new scalar word, not a sign at an
odd collision prime.

For the calculation use $Y=X^{M_2/8}$ and the normalized weight
$B=M_2F_n$. Modulo 16 the term of index $j M_2/8$ has coefficient
$8/j$ interpreted 2-adically, for $1\le j\le b=\lfloor8n/M_2\rfloor$,
where $b=12$ or 13. The constant drops. In the Laurent variable
$Y$, write $B=Y^8(1+U)$ where $U$ has even coefficients.
Then $B^{-1}=Y^{-8}(1-U+U^2-U^3)\bmod16$.
Direct Laurent arithmetic gives respectively for $b=12,13$:
- constant coefficient and evaluation at 1 of $B^{-1}$:
  $(4,5)$ and $(4,13)$;
- constant coefficient and evaluation at 1 of $B^{-2}$:
  $(0,9)$ and $(0,9)$.

For $M_2\ge4096$ no cyclic exponent of either inverse after
multiplication by $X$ or $X^2$ reaches zero modulo $n$.
Indeed any such exponent has form $rM_2/8+j$ with $|r|\le58$,
$j=0,1,2$. If this equals $kn$, then $|k|\le4$ and reduction
modulo 8 (as $n\equiv1\bmod8$) yields $k=j$. For $j=0$
one gets $r=0$. For $j=1,2$ this would make
$r=8j(n-1)/M_2$ an integer at most 27. Writing $n=s^2$
gives an odd factor of $n-1$ of size at least $(s-1)/2>27$
from the consecutive integers $(s-1)/2,(s+1)/2$, impossible.

Now $\operatorname{Tr}(P(X))=n[P]_0-P(1)$ in the cyclic
coordinate ring. The inverse traces are $(15,11)$ or $(7,3)$
modulo 16, while the three squared inverse traces for
$X^j B^{-2}$, $j=0,1,2$, are all 7. The quadratic jet is
$W((\operatorname{Tr}w)^2-\operatorname{Tr}(w^2))/2$ for
$w=1/B,X/B,(1-X)/B$. The normalized $W\equiv1\bmod8$
by the reciprocal-pair expansion of #790 summed over all
nonidentity roots (the sums of the third and fourth powers
are both $-1$). This gives the claimed $(R_2,X_2,K_2)$.
The scaling to $A=\lambda B$ multiplies linear jets by
$\lambda$ modulo 8 and leaves the quadratic jets unchanged,
as their scaling exponent $n-3$ is even. The remaining
seven small strict-Q3 roots $s=5,7,21,29,41,57,59$ are checked
by literal cyclic polynomial calculation, so no wrapping case
is presumed there.

The integral contact relation also gives $M\mid\mathcal N+\mathcal D$
for the tame corank-two carrier $M$ of the main theorem:
the same omitted-pair comparison proving the residue identity
holds modulo $p^{v_p(M)}$, because every non-pair term retains
a contact factor of at least that depth. To go beyond this
dyadic/odd congruence would require controlling the actual Jacobi
reciprocity at the remaining odd factors.
