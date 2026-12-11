# Fractional-edge lifts and the twisted inverse Frobenius cap

Refs #1, #498, #590, #593, #596–598. Target/exploration. No fixed target, route,
proof graph, final endpoint, or verifier change. Two complementary results:
a fast signed full-discriminant test at arbitrary rational edges of a
depth-one band, and an explicit zero-support bound for inverted Frobenius
packets (all depths). They do not select a prime for each prescribed degree.

## Project all residue classes in a single quotient ring

Let p be an odd prime and 1≤k<p. For r in a finite residue field of
characteristic p, in a free mod-p² lift of that field choose any lift R.
Write
[
  \Lambda(Y)=\sum_{i=1}^{p-1}Y^i/i,qquad
  T_m(r)=\sum_{j=1}^{m}r^j/j .
]
Compute the coefficients L_i(r) of `Λ(Y) mod (Y^k−r)` by reducing
`1−Y^p−(1−Y)^p` in the mod-p² quotient by `Y^k−R`, dividing the
coefficients by p, then reducing modulo p. Indeed every binomial coefficient
of the numerator is divisible by p, and
`(−1)^(i+1) binom(p,i)/p ≡ 1/i mod p`. Reduction by the monic polynomial
commutes with division of these coefficients. The computation uses no
division by k, root extraction, or splitting-field choice.

For 0≤c≤k put `m₀=min(p−1, floor(cp/k))`. Then
[
 T_{m_0}(r)=k\sum_{\ell=0}^{c-1}r^{\lceil \ell p/k\rceil}
 L_{(-\ell p)\bmod k}(r).
]
Proof: the integers 1≤j≤m₀ are exactly the rows
`ℓp<kj<(ℓ+1)p`, ℓ=0,…,c−1. There is no internal endpoint since p∤k.
In row ℓ, the bijection `i=kj−ℓp` lands in
`1≤i<p, i≡i₀=−ℓp mod k`. Then
`j=(i−i₀)/k+ceil(ℓp/k)` and `1/j=k/i` in the field.
This proves the formula even for m₀=0 or m₀=p−1, and for r=0
with the usual polynomial interpretation. Move from m₀ to m by at most
`|m−m₀|` terms. Thus the per-root cost is
`O(k² log p + |m−m₀|)` operations in the lifted coefficient ring plus
ordinary modular inversions for short correction terms. For fixed k and a
bounded offset this is logarithmic in p in this cost model, even at
e.g. 17/32. This is not a universal polylog algorithm for arbitrary m;
generic large cutoffs also admit other methods (e.g. Bostan–Gaudry–Schost,
[SICOMP 2007](https://specfun.inria.fr/bostan/publications/BoGaSc07.pdf),
on matrix products with linearly varying entries). Finite logarithm
background: Elbaz-Vincent and Gangl,
[On Poly(ana)logs I](https://www.cambridge.org/core/journals/compositio-mathematica/article/on-polyanalogs-i/EF2F5FA554C05986539284FE0BB4C5FA).
Everything used here follows from the binomial identity.

## Actual full angular unit, not a factorwise proxy

Assume p∤n, p≤n<p², write `n=bp+m`, and `H=H_b=sum(X^j/j,1≤j≤b)`.
Put `S=(X^n−1)/(X−1)`, `T=gcd(S,H)` monic over F_p, and `V=S/T`.
For every irreducible factor G of T, use its coefficient lift g and lift the
residue class x of X by
`R=x(1−(x^n−1)/n) mod (p²,g)`. This works because x^n−1 is divisible by
p there and gives the unique n-th root with this reduction. Set
`r=R mod p, w=r^p`. The exact mod-p² value at this root is
[
 pF_n(R)=\sum_{j=1}^b R^{jp}/j+
 p(1+(1+w+\cdots+w^{b-1})\Lambda(r)+w^bT_m(r)).
]
Group the nonmultiples of p into consecutive blocks and reduce their
coefficients modulo p; the multiples of p retain their mod-p² denominators
j. This proves the formula for arbitrary residue degree. If the first
divided value `u_G=pF_n(R)/p mod p` vanishes, this procedure reports an
unresolved deeper value rather than a squareclass.

Otherwise, for every G the local contribution over the unramified degree
deg(G) is deg(G) at depth one, with angular term
`N_{F_{p^deg(G)}/F_p}(u_G)`. Since `pF_n ≡ H^p mod p` and S is
squarefree at these primes, the total rational discriminant valuation is
`deg(T)−n+1`, and its angular unit is
[
 (-1)^{n(n-1)/2} n\,
 \operatorname{Res}(V,H)\prod_G \operatorname{Res}(G,u_G)\pmod p.
]
Here `Res(V,H)^p=Res(V,H)`. The factor n and power of p follow from
`disc(F_n)=(-1)^{n(n-1)/2} n Res(S,F_n)` because `F'_n=S`.
No search through all n roots is needed. In fact, to compute `V mod H`,
reduce `X^n−1` modulo `H (X−1) T` and divide the resulting polynomial
by `(X−1)T`; this works even when H has repeated roots. Resultant
reciprocity and the specified leading coefficient of H recover
`Res(V,H)` from that remainder. Factoring T and the modular powering in
this paragraph are separate costs not included in the per-root estimate.

## Twist-uniform inverse-support cap, including higher depths

For p>b and e≥1 the leading normalized harmonic at p^e is `H_b(X)^(p^e)`
when `floor(n/p^e)=b<p`. Multiplying F_n by p^e and reducing leaves
precisely the nonzero terms indexed by `jp^e`. Write
`K=L H_b/X`, `L=lcm(1,…,b)`, and `r=b−1`. For any integer a≥1
let
[
 D_{b,a}=\prod_{\zeta^a=1}
 \operatorname{Res}(K(X),X^r K(\zeta/X)).
]
This is a nonzero rational integer. It is an algebraic integer invariant
under conjugation. All complex roots of K have modulus >1: multiplying
by 1−X makes the constant term equal the sum of the magnitudes of the
remaining (nonpositive) coefficients. Equality on the unit circle would
require X=1 from the strict first coefficient difference, where K is
positive; inside the circle the inequality is strict. Thus no root and
twisted reciprocal of a root can agree. This is the strict elementary
[Eneström–Kakeya argument](https://www.jstage.jst.go.jp/article/tmj1949/20/2/20_2_126/_article/-char/ja).

For b≥2 the coefficient Euclidean norms of the two polynomials are at
most √2 L, by the telescoping upper bound for `sum 1/j²`. By Hadamard
on the 2r Sylvester rows,
`0<|D_{b,a}|≤(2 L²)^(ar)≤2^(ar(4b+1))`.
The last estimate uses `L_b≤4^b`:
`L_b/L_ceil(b/2)` divides the central binomial coefficient, since each
added prime power strictly above ceil(b/2) is detected by the floor terms
in its valuation. The central binomial coefficient is at most 2^b,
and at most 2^(b−1) for odd b because the two central terms are equal.
Induction proves the bound. For b=1 the harmonic has no nonzero root.

Suppose also p∤a and define D to be the number of distinct nonzero
roots α of `H_b mod p` with `α^(a(p^e+1))=1` in the algebraic closure.
For each such root `ζ=α^(p^e+1)` identifies a unique a-th root of unity,
and `ζ/α=α^(p^e)` is another harmonic root. In an unramified extension
containing the a-th roots of unity, their reductions are all distinct.
For each twist, the Sylvester matrix modulo p has nullity the degree of
the gcd of the two full degree polynomials, at least the number of
distinct assigned roots. Row elimination over the unramified valuation
ring shows the determinant valuation is at least this nullity. Adding
the valuations of the full product proves `p^D | D_{b,a}`.
In particular
[
   D\log_2 p\le a(b-1)(4b+1).
]
This rules out **every** zero on such twisted inverse packets once the
right side is smaller than `log₂ p`, uniformly in the depth e. For
example if a divisor d of n satisfies `d|a(p^e+1)`, no primitive
d-th root can supply a normalized zero in that range, including odd
residue degrees when the twist is nontrivial. It is a support cut for
a prescribed shape, not an angular sign rule or a replacement for
the moving-prime selector.

## Exact witnesses and replay

- `n=3^208` belongs to strict Q3 (dyadic exponent 329). At the 99-digit
  prime `p=32·3^204+1`, the band is b=2, m=floor(17p/32)−2, and the
  only singular factor is X+2. Generator 5 passes Lucas's criterion with
  complete factorization `p−1=2^5·3^204`. The normalized depth-one
  residue u is nonzero, so the **full** rational valuation is `2−n`
  (odd), not a conductor proxy. The angular unit is also nonsquare.
  Here `Res(V,H)=−n/3`: use `V(0)=1/2`,
  `V(−2)=n/6`, leading coefficient 1/2 of the degree-two H, and
  `2^n=−1 mod p`. The independent scalar calculation packs polynomial
  convolutions into integer multiplication and reverses the logarithm
  to use the complementary 15/32 projection.
- A different fractional witness is `n=3^44, p=14·3^39+1`, b=17,
  m=floor(5p/14)−17. The degree is strict Q3; T is one linear factor,
  hence the full valuation is again `2−n`. Both angular residues and
  the Lucas checks are independently replayed. Explicit values are in
  the script and the Lean module.
- The code checks exact arithmetic for arbitrary finite quotient rings
  (not just fields or split points), dense direct coefficient lifts
  on small actual degrees, and exact small twisted reciprocal
  resultants. Negative signs, depth flags, and absence of a singular
  factor are distinct outcomes. Large examples are exact, not
  representative coverage of all squares.

Run `python3 Yamamura/Research/check_fractional_band_projection.py --bound 251 --tower 350`
with Python 3.12.16, python-flint 0.9.0 and SymPy 1.14.0; then
`lake exe cache get`, `python3 -m unittest discover -s tests`, and
`python3 scripts/verify.py` with Lean/Mathlib v4.36.0. Lean checks
the index/weight/window invariants, modular powering, and the large
torsion, Euler and Lucas arithmetic. The resultant and local linkage
above is an ordinary mathematical proof; the large divided residues
are checked by both exact executables, not Lean.

First unresolved goal: for each prescribed Q3 odd square choose a
prime where an actual full valuation is odd or an angular unit is not
square. Rational edges enlarge the feasible set of exact singular
tests, but primality and negative signs at an admissible edge are
still unproved for arbitrary input.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.FractionalBandProjection` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,198 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.FractionalBandProjection` compiles under Lean 4.36 and is kernel-checked: the fractional projection residue/exponent identities, projection window arithmetic, modular powering, and the inverse Frobenius support cap input. Registered as graph node `fractional-band-projection-input`. The local/resultant arguments and inverse-support theorem remain unformalized.
