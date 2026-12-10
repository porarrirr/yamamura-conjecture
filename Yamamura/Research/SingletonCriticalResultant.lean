import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace Yamamura.Research.SingletonCriticalResultant

open Polynomial

set_option maxHeartbeats 600000

/-- Factor out a single certified lifted critical point. This works over a
    composite prime-square residue ring; no p-adic field is needed. -/
theorem factor_resultant {R : Type*} [CommRing R] [Nontrivial R]
    (f h : R[X]) (z : R) (m : ℕ) (hm : f.natDegree ≤ m) :
    ((X - C z) * h).resultant f (1 + h.natDegree) m =
      f.eval z * h.resultant f h.natDegree m := by
  have H := resultant_mul_left (X - C z) h f m hm
  rw [natDegree_X_sub_C, resultant_X_sub_C_left f m z hm] at H
  exact H

/-- The unit complementary resultant cannot erase a nonzero depth-one
    evaluation modulo p². Size arguments are explicit for base change. -/
theorem prime_square_does_not_divide (p : ℕ) [NeZero (p^2)]
    [Nontrivial (ZMod (p^2))]
    (g f : ℤ[X]) (h : (ZMod (p^2))[X]) (z : ZMod (p^2))
    (hg : g.map (Int.castRingHom (ZMod (p^2))) = (X - C z) * h)
    (hne : (f.map (Int.castRingHom (ZMod (p^2)))).eval z ≠ 0)
    (hu : IsUnit (h.resultant (f.map (Int.castRingHom (ZMod (p^2))))
      h.natDegree f.natDegree)) :
    ¬ ((p^2 : ℕ) : ℤ) ∣ g.resultant f (1 + h.natDegree) f.natDegree := by
  intro hd
  have hzero : (Int.castRingHom (ZMod (p^2)))
      (g.resultant f (1 + h.natDegree) f.natDegree) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^2)).2 hd
  rw [← resultant_map_map g f (1 + h.natDegree) f.natDegree
    (Int.castRingHom (ZMod (p^2))), hg] at hzero
  have hf : (f.map (Int.castRingHom (ZMod (p^2)))).natDegree ≤ f.natDegree :=
    natDegree_map_le
  rw [factor_resultant _ _ _ _ hf] at hzero
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at hzero
  have hz := congrArg (fun r : ZMod (p^2) => r * (↑u⁻¹ : ZMod (p^2))) hzero
  exact hne (by simpa [mul_assoc] using hz)

/-- At precision p a common root gives divisibility, independent of
    whether the complementary factor is a unit. -/
theorem prime_divides (p : ℕ) [NeZero p] [Nontrivial (ZMod p)]
    (g f : ℤ[X]) (h : (ZMod p)[X]) (z : ZMod p)
    (hg : g.map (Int.castRingHom (ZMod p)) = (X - C z) * h)
    (he : (f.map (Int.castRingHom (ZMod p))).eval z = 0) :
    (p : ℤ) ∣ g.resultant f (1 + h.natDegree) f.natDegree := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  change (Int.castRingHom (ZMod p)) (g.resultant f (1 + h.natDegree) f.natDegree) = 0
  rw [← resultant_map_map g f (1 + h.natDegree) f.natDegree
    (Int.castRingHom (ZMod p)), hg, factor_resultant _ _ _ _ natDegree_map_le,
    he, zero_mul]

end Yamamura.Research.SingletonCriticalResultant
