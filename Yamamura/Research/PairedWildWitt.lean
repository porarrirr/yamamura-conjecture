module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Yamamura.Research.PairedWildWitt

/-- The integer cyclic power trace: the full odd torsion algebra, before
    removing its identity factor. -/
def cyclicTrace (t k : ℕ) : ℤ := if t ∣ k then (t : ℤ) else 0

/-- Trace pairing of monomials for the weight `1 - X`. -/
def twistedEntry (t k : ℕ) : ℤ := cyclicTrace t k - cyclicTrace t (k + 1)

lemma middle_zero {h k : ℕ} (hk : 0 < k) (hb : k < 2 * h) :
    twistedEntry (2 * h + 1) k = 0 := by
  have hn : ¬ (2 * h + 1) ∣ k := Nat.not_dvd_of_pos_of_lt hk (by omega)
  have hn' : ¬ (2 * h + 1) ∣ k + 1 :=
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  simp [twistedEntry, cyclicTrace, hn, hn']

theorem interior_pairing {h i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hi' : i < h) (hj' : j < h) :
    twistedEntry (2 * h + 1) (i + j) = 0 :=
  middle_zero (by omega) (by omega)

theorem border_pairing {h i : ℕ} (hi : 1 ≤ i) (hi' : i < h) :
    twistedEntry (2 * h + 1) i + twistedEntry (2 * h + 1) (i + h) = 0 := by
  rw [middle_zero (by omega) (by omega), middle_zero (by omega) (by omega)]
  simp

theorem final_pairing {h : ℕ} (hh : 1 ≤ h) :
    twistedEntry (2 * h + 1) 0 + 2 * twistedEntry (2 * h + 1) h +
      twistedEntry (2 * h + 1) (2 * h) = 0 := by
  have hn : ¬ (2 * h + 1) ∣ 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hn' : ¬ (2 * h + 1) ∣ 2 * h :=
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hm : twistedEntry (2 * h + 1) h = 0 := middle_zero (by omega) (by omega)
  rw [hm]
  simp [twistedEntry, cyclicTrace, hn, hn']

/-- The two alternating deep lines cancel as two opposite pairs. -/
theorem opposite_pairing {R : Type*} [CommRing R] (p c x y u v : R) :
    c * x^2 - p * c * y^2 - c * u^2 + p * c * v^2 =
      c * (x - u) * (x + u) - p * c * (y - v) * (y + v) := by ring

theorem even_depth_window_parity (a v k : ℕ) (hk : 2*k ≤ a+v+1) :
    (a + v + 2 - 2 * k) % 2 = (a + v) % 2 ∧
    (a + v + 1 - 2 * k) % 2 = (a + v + 1) % 2 := by omega

theorem even_odd_power_mod_eight {p v : ℕ} (hp : p % 2 = 1) (hv : v % 2 = 0) :
    p ^ v % 8 = 1 := by
  have ha : p % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb : (p % 8) % 2 = 1 := by omega
  have hm : p ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    interval_cases h : p % 8 <;> norm_num at *
  have hv' : 2 * (v / 2) = v := by omega
  rw [← hv', pow_mul, Nat.pow_mod, hm, one_pow]
  decide

open scoped BigOperators in
theorem arithmetic_geometric_moment (p : ℤ) (k : ℕ) :
    (p - 1)^2 * (∑ j ∈ Finset.range k, ((j : ℤ) + 1) * p^j) =
      1 - ((k : ℤ) + 1) * p^k + (k : ℤ) * p^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [Nat.cast_succ, pow_succ]
    ring

example : (29 : ℕ)^29 % 59 = 1 := by decide
example : (77 : ℕ)^65 % 131 = 1 := by decide
example : (65 : ℕ)^105 % 211 = 1 := by decide
example : (176 : ℕ)^89 % 179 = 178 := by decide

example : (3 * 5 * 7 * 13 * 29 * 59 * 131 * 211 : ℕ)^2 =
    4167473277488773113225 := by decide
example : (4167473277488773113225 : ℕ) / 1049^7 = 2 := by decide
example : (845494 : ℕ) = 1049 * 806 := by decide

end Yamamura.Research.PairedWildWitt
