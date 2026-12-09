module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.CyclotomicMod8Input

/-- For exponent at least three, the Möbius factors in the cyclotomic mod-8 law are
congruential units congruent to one. -/
public theorem two_pow_add_one_mod_eight_of_three_le {e : ℕ} (he : 3 ≤ e) :
    (2 ^ e + 1) % 8 = 1 := by
  have h8 : 8 ∣ 2 ^ e := by
    have : 2 ^ 3 ∣ 2 ^ e := Nat.pow_dvd_pow 2 he
    simpa using this
  rcases h8 with ⟨q, hq⟩
  omega

/-- The exceptional factor `3` is its own inverse modulo `8`. -/
public theorem three_mul_three_mod_eight : (3 * 3) % 8 = 1 := by
  decide

/-- The same inverse fact in `ZMod 8`. -/
public theorem three_mul_three_zmod_eight : (3 : ZMod 8) * 3 = 1 := by
  decide

end Yamamura.Research.CyclotomicMod8Input
