module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.GcdFreeSplitting

/-- The gcd-splitting step preserves the represented factorization of each input. -/
public theorem gcd_split_factor_eq {a g : ℕ} (_hg : 0 < g) (hga : g ∣ a) :
    a = g * (a / g) := by
  rw [Nat.mul_div_cancel' hga]

/-- The strict product measure of the gcd-free squareclass algorithm decreases.
Indeed the old product `a*b` is `g` times the new product `g*(a/g)*(b/g)`. -/
public theorem gcd_split_product_decreases {a b g : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hg : 1 < g) (hga : g ∣ a) (hgb : g ∣ b) :
    g * (a / g) * (b / g) < a * b := by
  have hg0 : 0 < g := Nat.zero_lt_of_lt hg
  have haq : 0 < a / g := Nat.div_pos (Nat.le_of_dvd ha hga) hg0
  have hbq : 0 < b / g := Nat.div_pos (Nat.le_of_dvd hb hgb) hg0
  have hnewpos : 0 < g * (a / g) * (b / g) := by positivity
  have ha' : a = g * (a / g) := gcd_split_factor_eq hg0 hga
  have hb' : b = g * (b / g) := gcd_split_factor_eq hg0 hgb
  have hfactor : a * b = g * (g * (a / g) * (b / g)) := by
    calc
      a * b = (g * (a / g)) * (g * (b / g)) := by
        conv_lhs => rw [ha', hb']
      _ = g * (g * (a / g) * (b / g)) := by ring
  nlinarith [hfactor, hnewpos, hg]

end Yamamura.Research.GcdFreeSplitting
