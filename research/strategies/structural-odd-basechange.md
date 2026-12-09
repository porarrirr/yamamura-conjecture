# Transport a local odd root permutation to the rational Galois group

Refs #1 (target/exploration), #88 (prime-degree irreducibility), #143 (local two-factor theorem), and #236/#243/#257 (candidate structural witnesses). The declarations are independent of those PRs; the degree-three composition below is a separate reproducible check.

## What is proved

Let `K → L` be any field extension, and let `f : K[X]`. Take a splitting field `E/L` of `f.map` and a splitting-field copy `D/K` embedded in `E`. On the finite root sets, `permCongr_restrict` identifies the action of an `L`-automorphism of `E` with the action of its restriction to `D`, by conjugation through the root bijection. Thus `exists_odd_of_tower_odd` transports an arbitrary **odd** local root permutation without computing a discriminant, and `exists_swap_of_tower_swap` transports a **single transposition**. These statements are about the permutation on all roots, not just on a cluster.

- `exists_global_swap_of_quadratic_factor`: if over an extension of `K`, `f = q*r` with `q` separable irreducible quadratic and `r ≠ 0` split, the nontrivial automorphism of the splitting field of `q` exchanges its two roots and fixes every other root. That automorphism yields a transposition over `K`.
- `exists_global_swap_of_odd_complement`: it suffices that the splitting field of `r` have odd degree. A root of `q` generates a degree-two field, so it cannot lie in an odd-degree extension; the mapped quadratic stays irreducible. Odd degree is a sufficient condition, not a claim that every squarefree complement has odd-degree splitting field.
- `global_swap_of_padic_quadratic`: for a factorization over `ℚ_p` with a split nonzero complement and quadratic `(X-a)^2-b`, odd `v_p(b)` rules out a root. This criterion uses the local quadratic parameter only, not the discriminant of `f`.
- `global_swap_of_padic_quadratic_after_discrete_basechange`: the same odd-valuation quadratic remains irreducible after a normed base change whose norm values are still integral powers of p; unlike the odd-degree criterion, this also permits even-degree unramified base changes. The unchanged value-group hypothesis is explicit.
- `symm_of_alternating_and_odd`: for a separable polynomial, once the image of the root action contains the alternating group, any odd element gives the full symmetric group. `symm_of_prime_degree_and_swap` supplies a separate consumer for irreducible prime-degree polynomials, using primitivity and one transposition.

Checking the hypotheses of these criteria is essential. For instance, `(X²-2)(X²-8)` over `ℚ` has two distinct irreducible quadratics, but their splitting fields coincide, so the nontrivial element swaps **both** pairs and is even. Likewise a double root modulo `p` by itself does not distinguish an irreducible ramified quadratic from a split one, even with a split complement: `(X-1)(X-1-p)(X-2)` has a double residue at 1 for odd `p`, but all its roots are rational.

## Checked instance and replay

As a smoke test, the length-two factor of `F₃` over `ℚ₂` from #143 has a linear complement. The declarations below build the rational transposition and the isomorphism with `S₃` directly, without the previously used discriminant computation. This is a new proof route, **not a new degree in the proved range**.

To replay on the pinned toolchain, copy `Yamamura/Research/LongPrimeLocalDegree.lean` from #143 head `4e75dae8d30a3fc0026882dd989221b5ca18fc45` (blob `cf9143d2457e6fccc368c911c64f4226a6dcb566`), and `Yamamura/Research/{Core,PrimeIrreducibility}.lean` from #88 head `72b8d19cdad503dea7096fce319f16110a0d2899` (blobs `598d42ee0b793e112378e008be2185d6b895c48a`, `2477622ce8305f6ea8687888044c839461b4b449`) into a temporary checkout of this PR. Save the following as `Yamamura/Research/StructuralOddYamamuraThree.lean`. Run:

```sh
lake exe cache get
lake build Yamamura.Research.StructuralOddYamamuraThree
lake env leanchecker --verbose Yamamura.Research.StructuralOddYamamuraThree
```

```lean
import Yamamura.Research.StructuralOddPadic
import Yamamura.Research.LongPrimeLocalDegree
import Yamamura.Research.PrimeIrreducibility

open Polynomial Yamamura Yamamura.Research
open scoped Classical

namespace Yamamura.Research.StructuralOdd

/-- A concrete p-adic structural check: at p=2 the degree-three
truncation has an irreducible quadratic factor with linear complement.
It realizes a transposition without computing a discriminant. -/
theorem truncatedLog_three_swap :
    ∃ g : (truncatedLog 3).Gal, (globalAction (truncatedLog 3) g).IsSwap := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let F := (truncatedLog 3).map (algebraMap ℚ ℚ_[2])
  obtain ⟨a,b,haM,hbM,hai,hbi,had,hbd,h⟩ :=
    LongPrimeLocalDegree.long_band_two_factors 2 3 (by decide) (by decide)
  change F = C F.leadingCoeff*(a*b) at h
  have hF : F ≠ 0 := by
    apply (Polynomial.map_ne_zero_iff (algebraMap ℚ ℚ_[2]).injective).mpr
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [LongPrimeLocalDegree.truncation_natDegree (by decide : 0 < 3)]
    decide
  let r := C F.leadingCoeff*b
  have hr : F=a*r := h.trans (by dsimp [r]; ring)
  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hr
    exact hF hr
  have hrd : r.natDegree = 1 := by
    unfold r
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hF), hbd]
  exact exists_global_swap_of_quadratic_factor (truncatedLog 3) a r hr hr0 hai
    hai.separable had (Splits.of_natDegree_eq_one hrd)

theorem yamamura_three_via_padic_swap :
    Nonempty ((truncatedLog 3).Gal ≃* Equiv.Perm (Fin 3)) := by
  have hi := truncatedLog_irreducible_of_prime (by decide : Nat.Prime 3)
  have hd := LongPrimeLocalDegree.truncation_natDegree (by decide : 0 < 3)
  have hp : (truncatedLog 3).natDegree.Prime := hd.symm ▸ (by decide : Nat.Prime 3)
  obtain ⟨g⟩ := symm_of_prime_degree_and_swap hi.separable hi hp truncatedLog_three_swap
  exact ⟨g.trans (finCongr hd).permCongrHom⟩

#print axioms truncatedLog_three_swap
#print axioms yamamura_three_via_padic_swap

end Yamamura.Research.StructuralOdd
```

## First unresolved goal

At an odd prime above the degree with exactly one geometric double root and a squarefree complement, build the local quadratic and its split complement after a suitable unramified base extension. Prove that the completed-square parameter has odd normalized valuation using the local coefficient or critical-value calculation. The odd-degree complement variant already suffices when the complement's unramified residue degrees are all odd; for general residue degrees one needs to retain the ramified quadratic across an even-degree **unramified** extension. The criterion here does not yet construct those factors or pick a prime uniformly. A concrete first integration target is the reported `n=25, p=751` example in #236/#257; it tests the route on a square degree but does not address the universal third-quarter witness problem.


## A direct residue-action route (paper reduction)

The following sufficient criterion avoids constructing an unramified extension or invoking factor Hensel in the proof. Let `f` be monic and integral over `ℚ_p`, and suppose its reduction has exactly one double root `ā ∈ 𝔽_p` and is squarefree away from that root. Assume the residue factors outside the double root all have odd degrees. Expand at an integral lift `a`: require `v(c₀)=1`, `v(c₁)≥1`, and `v(c₂)=0`, with integral higher coefficients.

1. In a finite splitting field with the canonical extended norm, all roots are integral. Reducing their product factorization shows that exactly two roots reduce to `ā`, and every other root is uniquely determined by its residue. In the double cluster, the norm balance `|x-a|²=|c₀|` follows from `norm_sq_of_quadratic_cluster` (the integral higher tail has norm at most 1). The two roots are distinct: the reduction permits two with multiplicities, and a repeated root there would also annul the derivative, whose linear term has strictly larger norm than its constant term and higher terms when `p` is odd. Neither root lies in `ℚ_p`, where nonzero norms are integral powers of `p`.
2. The local Galois group preserves the norm and the double fiber. Some element exchanges the two roots, since a root fixed by all elements of the local Galois group would lie in `ℚ_p`.
3. Any local Galois element acts on the finite residue field by a power of Frobenius. Let `M` be the least common multiple of the degrees of the other residue factors. Then its `M`th power fixes all the complementary residues, hence their unique lifts. Because `M` is odd, the two roots in the double fiber are still exchanged. This last step is `isSwap_pow_odd_of_fixed_residues`. Transport the transposition itself to the rational splitting field, not just the sign on the double fiber.

The normalized polynomial `25 F₂₅` and the unnormalized `F₂₅` have the same local valuation data at `p=751` because 25 is a unit there. `StructuralOddAt25.lean` checks `v(F₂₅(80))=v(F'₂₅(80))=1` and `v(F''₂₅(80))=0` from exact rational evaluations; division by 2 does not change the last valuation. Independent exact finite-field replay gives the double residue 80 and complement factor degrees 1, 5, 17, so `M=85`. This reproduces the structural example of #236, but using odd-power isolation. Replay the residue computation with Python 3 and SymPy:

```python
from sympy import Poly, symbols, __version__
x = symbols("x")
p = 751
f = Poly(1 + sum(pow(k, -1, p)*x**k for k in range(1,26)), x, modulus=p)
c, factors = f.factor_list()
assert c == -30
assert [g.as_expr() for g, e in factors if e > 1] == [x-80]
assert sorted((g.degree(), e) for g, e in factors) == [(1,1), (1,2), (5,1), (17,1)]
assert all(g.is_irreducible for g, _ in factors)
print(__version__, "residue orbit degrees verified")
```

The arithmetic valuations and group-theoretic isolation are Lean theorems. The residue factor degrees here are exact **external computation**, and the integral-root reduction, derivative exclusion of repeated roots, and residue-field Frobenius action have **not** been connected to those theorems in Lean. This is not a new unconditional formal Galois-group result for degree 25, or a universal prime-selection theorem.
