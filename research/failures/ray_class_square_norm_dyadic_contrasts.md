# One-prime square-norm realization of dyadic contrasts

Refs #1, #465, #466, #467, #471. Exploration / auxiliary obstruction;
not a counterexample to the fixed Yamamura target. PR #471 gives an
**actual harmonic** signed column whose rational local squareclass is
trivial. The question here is whether combining arbitrarily many dyadic
digits, and excluding arbitrarily many small primes, could force an
odd rational valuation using reciprocity alone.

## Realization theorem

Let E/Q be a totally real cyclic extension of odd degree d >= 3 and
let sigma be any generator, with 2 completely split in E. Choose
m >= 1 and a tuple y in ((Z/2^m)^*)^d, with labels ordered so sigma
acts on value tuples by (sigma x)_i = x_(i-1). Assume the product of
the y_i is a square in (Z/2^m)^*. Let S be any finite set of odd
rational primes and M any positive cutoff. Then infinitely many
rational primes p > M, completely split in E and outside S, admit
a totally positive integral T with all of the following:

* T is exactly y modulo 2^m at the labeled dyadic places.
* T = 1 modulo q O_E for each q in S. In particular T is a square
  in every completion over these odd primes by Hensel.
* The entire support of (T) is two distinct ideals over p, related
  by sigma, each of valuation exactly one.
* N_(E/Q)(T) = p^2.

The same proof allows arbitrary finite congruence exponents at S.
Here p may depend on all the prescribed data, and there is no upper
bound on the first eligible p in this claim.

### Local algebra: exact criterion, not just a character test

For any abelian group U, the image of (u_i) -> (u_i u_(i-1)) on
U^d for d odd is exactly the tuples with product in U^2. Necessity
comes from multiplication. For sufficiency write d=2h+1 and use
u_i=y_i/u_(i-1) for i=1,...,2h. The closing equation reduces to

    u_0^2 = (product y_i) / (y_2 y_4 ... y_(2h))^2.

Thus a square root of the total product suffices, even in a finite
group with 2-torsion. This also proves the necessity of the square
condition at every precision for this construction.

### Lifting to one rational prime

Choose a positive generator candidate a in O_E with dyadic residues
u and congruent to 1 at S, using the ideal CRT then adding a large
rational integer divisible by the finite modulus. Let the narrow ray
modulus have finite part (2^m product_{q in S} q) O_E and all real
places. In the class of (a) there are infinitely many prime ideals
P of absolute residue degree one. Indeed the corresponding Frobenius
class in the ray class field has positive density by class field
theory and Chebotarev; degree >=2 prime ideals of norm <= X
contribute only O_E(sqrt(X)), whereas the ray class has asymptotic
c Li(X) with c>0. See [global class field theory and Chebotarev,
MIT 18.785](https://math.mit.edu/classes/18.785/2018fa/LectureNotes28.pdf).
Discard primes of E over the finite modulus, ramified rational
primes, and p <= M.

By equality of narrow ray classes, P(a)^(-1)=(delta) with delta
totally positive and congruent to 1 modulo the finite modulus
at its places. Thus pi=a delta is integral, totally positive,
generates P, and has the u residues. Since E/Q is Galois and p is
unramified of degree one, it splits completely. In particular
sigma(P) is distinct from P. Take T=pi sigma(pi). This gives all
four properties. The use of ray classes here does not assume
class number one or independent distribution of p in two
unrelated extensions.

## Consequence and its limit

At precision 8, every vector tau of even parity can be imposed as
y_i = 1+4 tau_i. More generally, any dyadic residues whose norm is
a square modulo the working precision can occur for an exact
rational square norm. This even holds after arbitrary finite
exclusion of small primes and after enforcing unit squareclasses
at any other finite set of primes. Thus a test of this data alone
cannot rule out square norms, already in a model with a single
pair of odd valuations, at an arbitrarily large p, rather than a
large collection of compensating columns. For the reciprocity
constructions of #465/#466, Hilbert reciprocity holds for these
elements too, so adding all contrasts obtained from the same
dyadic data does not remove the model. When a contrast is nonzero,
the sole odd support must supply it.

This construction does NOT realize the actual element formed by
harmonic critical values, prescribe the rational prime where the
pair lies, assert independence from extra conditions on that
prime, or constrain the conjugate sizes of actual harmonic
factors. It is not a limitation on all local or global methods.
It identifies the missing extra input: use an invariant of the
actual F_n beyond its dyadic residues and abstract signed
columns, e.g. the critical-root equations linking the two ideal
places of a candidate prime to factors from other conductors.

## Reproduction

`node Yamamura/Research/check_ray_class_square_norm.js` exhaustively
checks the abelian-group criterion for 87,616 unit tuples at seven
odd-cycle/modulus pairs, including targets outside the image.
It independently constructs the three dyadic embeddings modulo 8
of the cubic subfield of Q(zeta_31) via Gauss-period multiplication;
for all four even tau it exhibits a totally positive prime generator
with the claimed property. Its norm is obtained by an exact
multiplication determinant and certified prime by trial division.
These are finite checks, not verification of the ray-class theorem.
Lean, Mathlib cache, project tests and verifier were not run.
Formalization entry point: the odd-cycle image criterion, first over
finite unit groups, without the external ray class theorem.

## Lean verification status

`Yamamura.Research.RayClassSquareNorm` compiles under Lean 4.36 and is kernel-checked: the odd-cycle image necessity `∏(uᵢ·u_{σi}) = (∏uᵢ)²` over any full cyclic reindexing — the square-product constraint at every dyadic precision, the alternating recursion collapse `y₂(y₁u₀⁻¹)⁻¹ = y₂y₁⁻¹u₀`, and the closing-equation solution `(z/w)² = z²/w²`. Registered as graph node `ray-class-square-norm-input`. Global class field theory and Chebotarev density remain unformalized.
