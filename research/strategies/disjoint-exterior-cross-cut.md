# Disjoint exterior support for prime-square lower/upper cancellation

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7652395640).
This strengthens the single-orbit use of exterior determinants in
[#683](https://github.com/porarrirr/yamamura-conjecture/pull/683) and the
fixed-band analysis in [#780](https://github.com/porarrirr/yamamura-conjecture/pull/780).
Only overlap of the two different conductor packets is addressed.

## Exact criterion, with no search bound on the prime square

Let $n=q^2$ with $q$ an odd prime. Let $p\le n$ be an odd prime
different from $q$, $\nu=\lfloor\log_p n\rfloor$, and
$b=\lfloor n/p^\nu\rfloor$. Up to a root-of-unity monomial and a
scalar unit, the leading weight on the stationary roots is the
harmonic polynomial
$$
   P_b(Z)=\sum_{j=1}^b Z^{j-1}/j .
$$
The change $Z=X^{p^\nu}$ preserves both conductor orders. Let
$d=b-1$ and use the monic rescaling $bP_b$.

If the upper and lower packets both have a contact, then
$b<q$: for $p<q$ use $b<p$, and for $p>q$ use $b\le n/p<q$.
An upper orbit therefore cannot have the relative degree jump $q$.
The common orbit degree is
$f=\operatorname{ord}_{q^2}(p)=\operatorname{ord}_q(p)$.
It is at least 3: degree 1 would require $p\equiv1\bmod q^2$;
degree 2 would require $p=q^2-1$, which is even.
Both Frobenius orbits are disjoint, have length $f$, and each
has product 1. Indeed $p-1$ is coprime to $q$, and the geometric
norm exponent $(p^f-1)/(p-1)$ is divisible by $q^2$.
Their union is therefore a second norm-one subset of size $2f$.
In particular $d\ge2f$, and equality is impossible because the
product of all $d$ roots in that case is $b\not\equiv1\bmod p$.

Let $M$ be the companion of $bP_b$. The eigenvalues of
$\bigwedge^r M$ are the products over $r$-subsets, counted with
multiplicity. It does not matter if the full polynomial is
inseparable after reduction: the two disjoint irreducible orbits
still occupy separate geometric slots. Hence a cross prime
divides both exterior determinants for $r=f$ and $r=2f$,
evaluated at target 1 and cleared of their rational denominators.
When $r>d/2$ use the complement of size $d-r$ and target
$(-1)^d b$, the full root product. All these determinants
are nonzero in characteristic zero: the harmonic roots
have modulus at least $b/(b-1)>1$ by Eneström–Kakeya,
so no nonempty subset has product 1 even in the complement form.

## Denominator-safe determinant and modular computation

The $k$-subsets in the exterior companion have deterministic
shift columns until their maximum reaches $d-1$. If $I$ is not
terminal, the left-kernel equation is
$u(I+1)=\lambda u(I)$. Thus $u(I)=\lambda^{\min(I)}
u(I-\min(I))$. Keep only the coordinates with minimum zero
and their terminal equations. This is integral elimination
with unit pivots $-1$, so the reduced determinant equals the
original up to sign, with no division by the target $\lambda$.
There are $K=\binom{d-1}{k-1}$ terminal equations. With
$L_b=\operatorname{lcm}(1,\ldots,b)$, multiply each terminal
equation by $L_b$ to clear the *single* set of denominators.
This introduces only primes at most $b$, irrelevant since $p>b$.
In particular it is not necessary to scale every algebraic
root by $L_b$.

To check the gcd one determinant is computed exactly, choosing
the smaller reduced matrix. Use it as the modulus for the
other determinant after stripping all primes that can obstruct
the division in Newton identities. Those stripped primes
greater than $b$ are checked separately by literal finite-field
factorization and any possible exact root orders. Over the
remaining modulus, if $m_j$ are the ordinary power sums from
the companion, the exterior power sums are
$e_k(\alpha_1^j,\ldots,\alpha_d^j)$, computed by Newton identities
from $m_j,m_{2j},\ldots,m_{kj}$. The exterior determinant polynomial
is the exponential of the resulting negative power-sum series
divided by the index. All the required integers up to its
degree are invertible after stripping. Formal series inversion
and exponentiation are applied modulo the remaining, possibly
composite modulus, with no assumption that it is a field.
The final integer gcd is therefore an all-prime exclusion,
not a sampled list of test moduli. Nine independent dense
exterior matrices check the compressed integer values and the
composite-modulus calculation.

Even $f$ admits a separate faster test: both Frobenius orbits are
inverse-stable. Thus $\gcd(P_b,P_b^*)$ has degree at least $2f$.
The corresponding Sylvester rank drop is detected by an exact
Smith invariant, followed by the same finite-field root-order
tests. This does not rely on even valuation (even $f$ already
makes each conductor valuation even); it excludes the contacts.

## A uniform growing-band bound near saturation

Put $t=d-2f$. The zero-defect case was excluded above.
For $t\ge1$, the remaining $t$ roots have product $(-1)^d b$.
Thus just their complement determinant at this target suffices.
In the terminal representation its integer absolute value is at
most
$$
 L_b^{\binom{d-1}{t-1}}
       (b+2^t)^{\binom d t},
$$
because every harmonic root has modulus at most 2. The bound uses
the product of eigenvalue differences for the rational determinant
and then its exact number of denominator-clearing rows.
It is nonzero because otherwise the complementary $2f$ roots
would have product 1 in characteristic zero.

For fixed $t$ the logarithm is $O_t(b^t\log b)$.
Since $q^2$ divides $p^f-1$, a necessary condition for a
cross contact is $\log q=O_t(b^{t+1}\log b)$. In the
exponent-one bands, $p>q^2/(b+1)$ further improves this to
$\log q=O_t(b^t\log b)$. These are moving-band exclusions *at
fixed defect*, not bounds on all possible $f$ and $b$.
For instance $t=1$ is detected by the single short test
$P_b((-1)^d b)\equiv0\bmod p$. It imposes
$\log q=O(b\log b)$ in the exponent-one region.

## Two uniform moving-band corollaries

For arbitrary defect choose the smaller of the exterior sizes $f$
and $d-2f$. It is at most $\lfloor d/3\rfloor$.
Writing $\beta=3/2^{2/3}$, the binomial bound
$\binom{d}{k}\le (3/2)^d2^k\le\beta^d$ follows by taking the
$k$-th term in the binomial distribution with parameter $1/3$.
Also $\log L_b\le2b\log4$: for each dyadic interval $(u,2u]$,
its intervening prime powers contribute to the denominator-free
binomial coefficient $\binom{2u}{u}\le4^u$, by the factorial
valuation formula. Summing dyadically and rounding $b$ up
gives the stated bound.
The smaller determinant therefore has
$\log |E|\le6b\log(2)\,\beta^{b-1}$, since the two possible
targets have absolute value at most $b$ and every eigenproduct
has absolute value at most $2^k$. From $q^2\mid p^f-1$, any
cross contact requires
$$
 \log q< \tfrac32\log(2)\, b^2\,\beta^{b-1}.
$$
This is a uniform disjoint-orbit bound, without assuming fixed defect.

For even $f$, every exact cross contact forces not just division
of the reciprocal resultant but **$p^{2f}$** division: the two
distinct inverse-stable orbits give nullity at least $2f$ of
the integer Sylvester matrix modulo $p$, so at least $2f$
Smith invariants are divisible by $p$. The archimedean
Hadamard bound for the reciprocal resultant of the integer
$L_bP_b$ is $\log|\operatorname{Res}|\le
2(b-1)\log(\sqrt b\,L_b)=O(b^2)$. Its determinant is nonzero
since the original roots are strictly outside the unit circle
and their inverses strictly inside. Since $4\log q<2f\log p$,
this even-degree sector requires $\log q=O(b^2)$ irrespective
of the leading exponent. Neither estimate detects or excludes
an individual angular sign when there is no cross contact.

## Sign follow-up: the whole odd-degree contact is unique in these bands

The disjoint subset argument does not require two different conductors.
Each orbit of degree $f\ge3$ is itself norm one, also when both orbits
are in the lower or both are in the upper packet. The finite order
check can therefore accept any two distinct norm-one factors of order
$q$ or $q^2$. For all odd $f\ge3$ this stronger check eliminates two
orbits in bands 1–17 (including two within the same packet).
In addition it proves the same for $f=3$ through band 20 and for
$f=7$ in band 18. The cases $f=1$ and even $f$ are not part of
this stronger uniqueness claim.

At one of these odd-degree primes with locally square determinant,
an orbit of positive depth, if present, has even depth: it is the
only one, its orbit size is odd, and the norm valuation must be even.
After square rescaling the trace blocks are therefore all unimodular.
Multiplication by $1-X$ preserves the depths because $p\ne q$.
Thus both local Hasse signs are **+1** there; if the unique
depth was odd, it would instead directly witness nonsquareness.
This does not remove the fully split $f=1$ angular sector nor the
higher odd-degree bands or above-degree contacts.

The added tests use the same exact candidate certificates; only
the final order filter changes from one in each layer to any two.
In band 17 the degree-5 and degree-7 certificates have no residual
candidate, and the cubic candidates 233 and 2909 fail the stronger
order check. Full saturation still excludes the remaining
degree-8 endpoint; even-degree cross rows pass the reciprocal check.

## Exact certified ranges and status

The default replay checks **all prime squares and both conductor
packets for bands 1–16** (the first six are ruled out by $f\ge3$,
and full saturation is impossible). The optional band-17 run extends
the same full exclusion through 17. Additionally the same
complete method rules out the cubic cross-overlap through band 20,
and the independent reciprocal Smith cut rules out even-degree
cross-overlap through band 30. These exclude overlap in the given
sectors for *arbitrarily large* $q$, not just a finite prime-square
range. For instance the otherwise nonempty $b=12,p=13,f=3$ case
has two degree-three factors, but $13^3-1=2^2\cdot3^2\cdot61$
has no square of a prime greater than $b$ dividing it, so neither
can be an upper orbit of the required order.

    python3 Yamamura/Research/check_disjoint_exterior_cross_cut.py
    python3 Yamamura/Research/check_disjoint_exterior_cross_cut.py --min-band 17 --max-band 20 --only-degree 3
    python3 Yamamura/Research/check_disjoint_exterior_cross_cut.py --min-band 17 --max-band 30 --only-even
    python3 Yamamura/Research/check_disjoint_exterior_cross_cut.py --min-band 17 --max-band 17
    python3 Yamamura/Research/check_disjoint_exterior_cross_cut.py --odd-orbit-uniqueness
    python3 Yamamura/Research/check_disjoint_exterior_cross_cut.py --odd-orbit-uniqueness --min-band 17 --max-band 17
    python3 scripts/verify.py

Lean checks the disjoint product and the division-free
shift-chain reduction. The Frobenius identification, companion
spectral argument, modular determinant replay, and bounds are
written or exact executable proofs, not a formal target theorem.
Internal contact patterns in either conductor, larger odd-degree
bands, above-degree overlaps and the actual pointwise odd witness
or two-sign incompatibility remain open.
