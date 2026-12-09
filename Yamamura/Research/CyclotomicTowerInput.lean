module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.CyclotomicTowerInput

open Polynomial

/-- The coprime-layer cyclotomic expansion `Φ_t(X^p) = Φ_{tp}(X)·Φ_t(X)` for
prime `p ∤ t`: the exact identity behind the q-tower factor separation. -/
public theorem cyclotomic_expand_coprime_layer {p t : ℕ} (hp : p.Prime) (hdiv : ¬ p ∣ t)
    (R : Type*) [CommRing R] :
    expand R p (cyclotomic t R) = cyclotomic (t * p) R * cyclotomic t R :=
  Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp hdiv R

/-- Hence the lifted layer `Φ_{tp}` divides the expanded polynomial `Φ_t(X^p)`. -/
public theorem cyclotomic_lifted_layer_dvd_expand {p t : ℕ} (hp : p.Prime) (hdiv : ¬ p ∣ t)
    (R : Type*) [CommRing R] :
    cyclotomic (t * p) R ∣ expand R p (cyclotomic t R) := by
  rw [cyclotomic_expand_coprime_layer hp hdiv R]
  exact dvd_mul_right _ _

/-- The aligned-layer expansion: once `p ∣ n`, lifting is exact with no
complementary factor, `Φ_n(X^p) = Φ_{np}(X)`. -/
public theorem cyclotomic_expand_aligned_layer {p n : ℕ} (hp : p.Prime) (hdiv : p ∣ n)
    (R : Type*) [CommRing R] :
    expand R p (cyclotomic n R) = cyclotomic (n * p) R :=
  Polynomial.cyclotomic_expand_eq_cyclotomic hp hdiv R

/-- Expanding the coprime layer twice separates exactly the first two lifted
factors: the residual aligned layer contributes `Φ_{tp²}` and the original
coprime step contributes `Φ_{tp}·Φ_t`. -/
public theorem cyclotomic_expand_twice_factorization {p t : ℕ} (hp : p.Prime) (hdiv : ¬ p ∣ t)
    (R : Type*) [CommRing R] :
    expand R p (expand R p (cyclotomic t R)) =
      cyclotomic (t * p * p) R * (cyclotomic (t * p) R * cyclotomic t R) := by
  rw [cyclotomic_expand_coprime_layer hp hdiv R, map_mul,
    cyclotomic_expand_aligned_layer hp ⟨t, mul_comm t p⟩ R,
    cyclotomic_expand_coprime_layer hp hdiv R]

end Yamamura.Research.CyclotomicTowerInput
