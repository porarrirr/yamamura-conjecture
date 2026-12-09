module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.BandTwoCyclotomicOrder

open Polynomial

/-- Over `ZMod p`, a root of the `n`th cyclotomic polynomial is primitive when `p∤n`. -/
public theorem orderOf_of_cyclotomic_root_zmod
    (p n : ℕ) [Fact p.Prime] (hpn : ¬ p ∣ n) {x : ZMod p}
    (hroot : (cyclotomic n (ZMod p)).IsRoot x) :
    orderOf x = n := by
  have hn0 : (n : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    exact hpn
  have : NeZero (n : ZMod p) := ⟨hn0⟩
  exact (isRoot_cyclotomic_iff.mp hroot).eq_orderOf.symm

/-- Band-2 collision immunity in exact order form: two even conductor orders
forced by cyclotomic roots cannot be distinct. -/
public theorem bandTwo_order_collision_unique
    (p d₁ d₂ : ℕ) [Fact p.Prime]
    (hp₁ : ¬ p ∣ 2 * d₁) (hp₂ : ¬ p ∣ 2 * d₂)
    (h₁ : (cyclotomic (2 * d₁) (ZMod p)).IsRoot 2)
    (h₂ : (cyclotomic (2 * d₂) (ZMod p)).IsRoot 2) :
    d₁ = d₂ := by
  have ho₁ := orderOf_of_cyclotomic_root_zmod p (2 * d₁) hp₁ h₁
  have ho₂ := orderOf_of_cyclotomic_root_zmod p (2 * d₂) hp₂ h₂
  omega

end Yamamura.Research.BandTwoCyclotomicOrder
