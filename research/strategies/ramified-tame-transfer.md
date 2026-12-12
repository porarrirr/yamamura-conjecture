# Descend the wild cyclic trace at shallow nonidentity contacts

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7640329698)), #693, #697, #700. Exploration, fixed constant one.

## Orbitwise compression

Let \(n\) be an odd square and \(p\) an odd degree prime. Write
\(n=am\), \(a=p^s\), \(s=v_p(n)\), \(p\nmid m\), and let \(p^h\)
be the largest power of \(p\) at most \(n\). Write \(A=L F_n\).
Each tame orbit has a representative \(y\) with \(y^m=1\) in an
unramified field \(K/\mathbb Q_p\). The fibre is \(z=yt\), \(t^a=1\),
and \(y=1\) is the only fibre from which the root \(z=1\) is omitted.

For \(y\ne1\) put \(d_y=v_p(A(y))\), with \(v_p(p)=1\).
**If \(0\le d_y\le h-s+1\), replace the entire wild fibre in both
trace forms by the two unramified forms**
\[
   \operatorname{Tr}_{K/\mathbb Q_p}(A(y)x^2),\qquad
   \operatorname{Tr}_{K/\mathbb Q_p}((1-y)A(y)x^2).
\]
The removed terms are hyperbolic, with square determinant, odd-place
Hasse sign \(+1\), and dimension divisible by eight. This is an
orbitwise replacement even if the other fibres do not meet the bound.
For \(y=1\) in the same range, its critical fibre contributes only
square determinant and sign \(+1\) to both by the proof of #700
(which also applies to \(d_y=0\)). Consequently if all fibres meet the
bound, the complete local determinant squareclasses and Hasse pair
are those on the nonidentity tame algebra. There is no assumption
that the full determinant is square.

### Proof

In \(\mathcal O_K[t]/(t^a-1)\), the representative of \(A(yt)\) is
divisible by \(p^{d_y}\). Indeed, modulo this precision, every
surviving monomial exponent \(j\) has \(v_p(j)\ge h-d_y+1\ge s\).
It folds to a constant in \(t\), and the resulting constant is
\(A(y)\equiv0\bmod p^{d_y}\). For \(d_y=0\) the divisibility is vacuous.
After division, evaluation at \(t=1\) is a unit. In every local
field of the fibre \(t\) reduces to 1, so \(A(yt)/A(y)\) has residue 1
and is a square by Hensel. For \(y\ne1\), \((1-yt)/(1-y)\) also has
residue 1. Both trace weights are therefore scalar on the whole
wild cyclic algebra over \(K\) up to multiplication by a square.

The Gram matrix of the unweighted wild cyclic trace divided by the
square \(a\) is the inversion permutation. It gives a line of square
coefficient and \((a-1)/2\) hyperbolic planes. Scaling and transferring
through the unramified \(K/\mathbb Q_p\) preserves hyperbolicity of the
planes: the two isotropic halves pair perfectly by the trace pairing.
If \(f=[K:\mathbb Q_p]\), there are \(f(a-1)/2\) planes after transfer,
a multiple of four. Their determinant is a square, and their Hasse
sign at odd \(p\) is \(+1\). Orthogonal sum with them does not change
the remaining determinant squareclass or sign, proving the replacement.

In particular, on the descended algebra if all nonidentity \(d_y\)
are even, the two signs are \(+1\): each unramified trace of a unit
has a unimodular diagonal, multiplied by an even power of \(p\).
If exactly one nonidentity orbit has odd depth and its degree is
odd, both complete determinants are nonsquare local classes.
There is also an exact formula for the full cleared critical
resultant's valuation (not merely its parity):
\[
 v_p(\operatorname{Res}(S_n,A))
  =(a-1)d_1+a\sum_{y\ne1\text{ orbits}} [K_y:\mathbb Q_p]d_y.
\]
Division by \(A(y)\) gave a unit in every field; its norm cannot
affect this valuation.

## Actual nonidentity ramified collisions in strict Q3

* At \(111^2=12321,\ p=37\), the tame algebra has dimension only 8,
  while the stationary wild fibre has size 1,369. The complete
  exceptional tame factor is \(X+11\); its depth is 1, and all
  other depths including the identity are 0. The full cleared
  critical resultant has odd valuation 1,369.
* At \(465^2=216225,\ p=31\), the tame dimension is 224 and the
  complete exceptional tame factor is \(X+24\) of depth 1.
  The full cleared critical resultant has odd valuation 961.
* At \(117^2,\ p=3\), the only exceptional tame factor is the
  identity. The descended determinant is a unit square and both
  signs are \(+1\), independently agreeing with #700.

Here the exact finite inputs are from \(p^h F_n\); the omitted
factor \(L/p^h\) is a unit and cannot change the determinant
squareclasses (all total dimensions are even). Reported tame
Hasse signs at odd determinant valuation are only for these
normalized inputs. At even valuation the scaling unit does not
affect Hasse signs, so the signs at the \(117^2\) control are those
of the actual two forms as well.

The code checks exceptional factors using a gcd in characteristic
\(p\) and lifts \(y\) to the finite-precision unramified algebra.
A residue lift raised to \(p^{f(k-1)}\) gives the unique tame root
modulo \(p^k\) provided the lifted value satisfies \(y^m=1\), also
checked. The compressed coefficient sum at denominator level
\(v\) modulo \(p^k\) has period \(m p^{k-h+v}\) in the prime-to-\(p\)
index: the residue mod \(m\) sets the exponent and the index mod
\(p^{k-h+v}\) sets the inverse. Each whole period sums to zero in
each coefficient, since units pair with their negatives modulo the
odd prime power. The code checks this truncation against direct
sums, and independently diagonalizes the compressed matrices.

Replay \`python3 Yamamura/Research/check_ramified_tame_transfer.py\`
with Python 3.12.16 and Python-FLINT 0.9.0. Lean checks denominator
visibility, dimension, and odd-orbit parity; the transfer argument is
a paper proof. These two explicit odd valuations exclude the proposed
simultaneous local-square condition at the two actual collision
degrees irrespective of any other collision primes. Open: beyond-gap
orbits and the case of multiple odd-depth orbits with an even total
residue degree; neither the local compression nor a finite search
settles simultaneous matching across all primes.
