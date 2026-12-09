module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura

/-- In the band `q ≤ n < 2q`, the only positive multiple of `q` up to `n` is `q` itself. -/
theorem eq_of_dvd_of_le_of_lt_two_mul {q n k : ℕ}
    (hn : n < 2 * q) (hk0 : 0 < k) (hkn : k ≤ n) (hk : q ∣ k) :
    k = q := by
  obtain ⟨t, rfl⟩ := hk
  have ht0 : 0 < t := by
    by_contra ht
    have ht' : t = 0 := Nat.eq_zero_of_not_pos ht
    subst t
    simp at hk0
  have ht2 : t < 2 := by
    by_contra ht
    have ht2 : 2 ≤ t := Nat.le_of_not_lt ht
    have hmul : q * 2 ≤ q * t := Nat.mul_le_mul_left q ht2
    omega
  have ht1 : t = 1 := by omega
  rw [ht1, mul_one]

/-- The positive multiples of `q` in the band `[1,n]` form the singleton `{q}`. -/
theorem filter_dvd_Icc_eq_singleton {q n : ℕ} (hq : 0 < q)
    (hqn : q ≤ n) (hn : n < 2 * q) :
    (Finset.Icc 1 n).filter (fun k => q ∣ k) = {q} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hk0, hkn⟩, hk⟩
    exact eq_of_dvd_of_le_of_lt_two_mul hn hk0 hkn hk
  · intro hk
    rw [hk]
    exact ⟨⟨hq, hqn⟩, dvd_rfl⟩

end Yamamura
