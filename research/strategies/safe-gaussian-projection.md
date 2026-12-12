# A fixed integer cut for the odd-order lower packet

Refs #1, #655, #657. This is a global obstruction to the proposed odd-order
selector, and an exact local profile where that selector does apply. It
does not decide the full rational discriminant in general.

Let q ≡ 3 (mod 4) be prime, q | n, and A be the length-q cyclic coefficient
vector of L_n F_n, L_n = lcm(1,...,n). Use the cyclic algebra with X^q = 1
and involution i(X)=X^(-1). Write S = 1+...+X^(q-1). Take the actual integer
vectors
```
J = Σ_(j mod q) χ_q(j) X^j,     E = A + i(A),     D = A − i(A),     B = JE,
M_ij = q D_i D_j + B_i B_j.
```
The coefficient at index j always means its representative in [0,q).
Set C = gcd of all M_ij, including the diagonal, and C_diag = gcd of all
M_ii. These are fixed integers depending only on (q,n), not on p or the
size of its gap from n. One can use any subset of the entries for a
necessary divisibility cut. Also, any nonzero 2×2 minor of the two coefficient
vectors bounds this same content: C divides every such minor. In fact,
M_ii M_jj − M_ij² = q(D_i B_j − D_j B_i)², and q is squarefree, so
prime valuations give the divisibility with no exceptional prime.

## Gaussian identity and two-orbit criterion

Here i(J) = −J, JS = 0 and J² = S − q. The coefficient of J² at zero
is −(q−1). At a nonzero j, scale the summation variable by j; the coefficient
is −Σ_t χ_q(t(t−1)) = 1. The last sum is −1: the number of solutions of
y²=t(t−1) is q plus the sum, and the change u=2t−1, v=2y gives
(u−v)(u+v)=1, with exactly q−1 solutions.

For any prime p ≠ 2,q, take a primitive q-th root x in the algebraic
closure of F_p. Then J(x)²=−q; let τ=J(x). For any a≠0 mod q,
J(x^a)=χ_q(a)τ. Thus the two sectors are exactly the two index cosets.
If p has order (q−1)/2 mod q, these sectors are the two irreducible
Frobenius orbits and τ is in F_p (p lies in the square subgroup).
Inversion interchanges them. At a root of either sector,
D and E are the difference and sum of the two actual values A(x^a)
and A(x^(−a)).

Consequently, A vanishes on the + sector iff B=−τD as cyclic vectors.
It vanishes on the − sector iff B=τD. Indeed on the + sector
B+τD=2τA and on the − sector B+τD=−2τ i(A).
Those two evaluations both represent values from the + sector.
Similarly B−τD evaluates to 2τ i(A) on + and −2τ A on −.
All vectors on the left have augmentation zero, so an identity at all
primitive roots is an identity in the whole cyclic algebra; the root 1
does not introduce an extra coordinate.

The sign-free form is exact: all M_ij vanish iff B=τD or B=−τD.
The forward direction uses an index with D_i≠0; its diagonal gives a
sign and the off-diagonals propagate the same sign to every coordinate.
If D is zero then all diagonal equations force B=0. Conversely either
signed identity gives all zero entries. Using diagonals alone is enough
for exclusion but cannot in general enforce a common sign.

Therefore in the order-(q−1)/2 sector the lower packet vanishes modulo p
**iff p divides C**. At order q−1 it can vanish only if all primitive roots
vanish, which also forces p | C (both signed vectors are zero). This gives
a finite candidate list for an entire sector at once. For safe q=2r+1
with r odd prime, no other nonsplit orders apart from 2 are possible.
At order 2 the actual norm's valuation is even, since every orbit has
length 2 and each conjugate has the same valuation. Thus if C has no odd
divisor, odd lower norm valuations at odd p≠q must arise at p≡1 mod q.

## Exact p-adic depths and actual gap tests

At order (q−1)/2, lift τ to a root of Z²+q over Z_p, with the branch
identified by J. In the unramified product algebra, capped valuations
of all coordinates are equivalent to capped divisibility of the entire
coefficient vector: reduction is etale, and the decomposition,
including the factor at 1, is an integral isomorphism. For every k,
the minimum p-adic coefficient depth of B+τD modulo p^k is exactly the
depth of A in the + sector, capped at k; B−τD gives the − depth.
This uses the same evaluation identities over the unramified extensions.
The lower rational norm valuation is r times the sum of the two depths,
where r=(q−1)/2. At p>n the L_n factor is a p-unit, so the depths are
also those for F_n.

For quick tests at p=n+g, g=2h, replace A by X^(−h)F_n on q-torsion,
reducing coefficients mod p. This is a unit factor and changes no
vanishing or depth. The published project derivation in #653 identifies
the symmetric side E at all nonidentity roots with the short coefficient
vector having entries 1 at ±h, 2/h at 0 and
1/i+1/(2h−i) at ±(h−i) for 1≤i<h, with indices reduced modulo q.
A discrepancy of E by a multiple of S disappears in B=JE. One row of
M can then be computed from two length-O(n/q) harmonic rows and the
short vector. For precision p² and higher use the actual E, not this
mod-p shortcut. At n=49,p=277, the row j=1 gives zero in the diagonal
test, but the row j=2 does not: −M_22=276 modulo 277 in this shifted
coordinate. The full torsion gcd is zero.

## Uniform exact 2-part

Suppose n>1 and q≥7. Only k=2^floor(log₂ n) contributes an odd coefficient
to A: L_n has that valuation and k is the unique multiple of that power
in [1,n]. The constant term L_n is even. Thus A=a X^m+2H for odd a and
m≠0 mod q. Since J≡S−1 mod 2 and E has even augmentation, B≡D mod 2;
every entry of M is even. In fact v₂(C)=1, independently of H:

* At m both D_m and B_m are odd. At i≠±m both D_i and B_i are even.
  Modulo 4, B_i+D_i is a(χ_q(i−m)+χ_q(i+m)): the contribution from
  2H cancels, by J≡S−1 mod 2 on the symmetric part of H.
* There exists an i with χ_q(i−m)=χ_q(i+m)≠0. In fact the sum
  Σ_i χ_q(i²−m²)=−1 by the same hyperbola count, and the number of +1
  terms is (q−3)/2. Such i is not ±m or 0. For that i, B_i+D_i=2 mod 4.
  Multiplying an even class mod 4 by any odd class leaves it unchanged,
  so M_(m,i)=2 mod 4.

This proves an exact power of 2, not that C lacks odd factors uniformly.

## Exact evidence and scope

For (q,s) = (7,7), (7,21), (11,11), (23,23), (47,47), (59,59), (83,83),
with n=s², exact integer arithmetic gives C_diag=4 and C=2. In particular
the strict-Q3 degrees 49, 441, 3481 and 6889 have **no prime at any
size in the relevant odd Frobenius sector** for the indicated lower
conductor q. For 441 this is its actual conductor-7 factor, not all
conductors dividing 21. At 49 even the first two *unshifted* diagonal
entries have gcd 4; Lean checks the denominator L_49, cyclic sums and
this gcd. The result eliminates a universal lower-odd-order selector
even if the search is not constrained to close or above-degree primes.
It does not rule out fully split odd-valuation primes, nor angular
nonsquare units at unit primes, nor witnesses in other conductors.

Positive controls with distinct purposes:
* Outside strict Q3, at n=9, q=3, p=3137311 the exact tensor is nonzero
  but divisible by p; the two independent sector depths are 1,0
  and the full torsion gcd has degree one, so v_p of the full
  discriminant is 1. Here order 1 has precisely the two degree-one
  orbits (q−1=2), and there is no assumed upper order jump.
* At strict-Q3 n=49,p=88725463, where p≡1 mod 7, there is one split
  root of depth one and no other torsion singular root, independently
  checked by the full gcd and a seventh-root lift. Both sector vector
  minima are zero! This is precisely why inferring a whole norm
  valuation from those two minima requires a single orbit per sector.
  This prime is the known split control of #655.

Replay: `python3 Yamamura/Research/check_safe_gaussian_projection.py`
(Python 3.12, SymPy 1.14 for the split-root enumeration), then
`python3 scripts/verify.py`. The finite-field/cyclotomic arguments are
written mathematics; Lean checks Gram necessity/converse, the mod-4
arithmetic bridge, and the degree-49 fixed arithmetic obstruction.

Next obligation: move the existence argument to the actual split rows
or directly to the full normalized unit's quadratic character. The
Gaussian odd-order row is now ruled out at strict-Q3 examples by an
all-prime certificate, not merely low search density.
