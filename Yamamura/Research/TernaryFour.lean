module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

/-! # A square-class test for four consecutive ternary conductors -/

public section
namespace Yamamura.Research.TernaryFour

private theorem residues {K : ℕ} (hk : 17 ≤ K)
    (hc : K % 12 = 2 ∨ K % 12 = 4 ∨ K % 12 = 6 ∨ K % 12 = 8) :
    let d := 3^(K-3)
    d % 8 = 3 ∧
    ((1 + 2*d) % 5 = 0 ∨ (1 + 4*d) % 7 = 0 ∨ (1 + 4*d) % 13 = 0) ∧
    ((1 + 8*d) % 5 = 0 ∨ (1 + 8*d) % 7 = 0 ∨ (1 + 8*d) % 13 = 8) := by
  have hp : 3^12 ≡ 1 [MOD 3640] := by decide
  have he : 3^(K-3) ≡ 3^((K-3)%12) [MOD 3640] := by
    have h := (hp.pow ((K-3)/12)).mul_left (3^((K-3)%12))
    rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at h
  have hj : (K-3)%12 = 11 ∨ (K-3)%12 = 1 ∨ (K-3)%12 = 3 ∨ (K-3)%12 = 5 := by omega
  dsimp only
  rcases hj with h | h | h | h <;> rw [h] at he <;> unfold Nat.ModEq at he <;> omega

private theorem prime_mod {p : ℕ} (hp : p.Prime) (hl : 13 < p) :
    p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 13 ≠ 0 := by
  have aux (m : ℕ) (hm : 1 < m) (hu : m ≤ 13) (he : p % m = 0) : False := by
    have := hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero he)
    omega
  exact ⟨aux 5 (by decide) (by decide), aux 7 (by decide) (by decide),
    aux 13 (by decide) (by decide)⟩

private theorem pair {x z y : ℕ}
    (hx : x = 1 ∨ x % 8 = 7 ∨ x % 8 = 5)
    (hz : z = 1 ∨ z % 8 = 3)
    (h : (x * z * y^2) % 8 = 1) : x = 1 ∧ z = 1 := by
  have hs : y^2 % 8 = 0 ∨ y^2 % 8 = 1 ∨ y^2 % 8 = 4 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt y (by decide : 0 < 8)
    interval_cases (y % 8) <;> decide
  rw [Nat.mul_mod, Nat.mul_mod x z] at h
  rcases hx with h₁ | h₁ | h₁ <;> rcases hz with h₂ | h₂ <;>
    rcases hs with h₃ | h₃ | h₃ <;> rw [h₁, h₂, h₃] at h <;>
    first | exact ⟨h₁,h₂⟩ | exact absurd h (by decide)

/-- Assume the small squarefree part has been reduced to possible prime
factors 1+a*d for a=2,4,6,8. For a=8 use the necessary quadratic character
test at 13. The congruence modulo eight then eliminates all four. -/
theorem square_of_top_four {K d N y u v w z : ℕ} (hk : 17 ≤ K)
    (hc : K % 12 = 2 ∨ K % 12 = 4 ∨ K % 12 = 6 ∨ K % 12 = 8)
    (hd : d = 3^(K-3))
    (hu : u = 1 ∨ (u = 1 + 2*d ∧ u.Prime))
    (hv : v = 1 ∨ (v = 1 + 4*d ∧ v.Prime))
    (hw : w = 1 ∨ w = 1 + 6*d)
    (hz : z = 1 ∨ (z = 1 + 8*d ∧ z.Prime ∧ ∃ a : ℕ, a^2 % 13 = z % 13))
    (hN : N = u*v*w*z*y^2) (hmod : N % 8 = 1) : N = y^2 := by
  have ht := residues hk hc
  dsimp only at ht
  rw [← hd] at ht
  obtain ⟨hd8, hx, hz8⟩ := ht
  have hlarge : 13 < d := by
    rw [hd]
    exact lt_of_lt_of_le (by decide : 13 < 3^3)
      (Nat.pow_le_pow_right (by decide) (by omega))
  clear hk hc hd
  have z1 : z = 1 := by
    clear hu hv hw hN hmod hx hd8
    rcases hz with h | ⟨he,hp,a,ha⟩
    · exact h
    have hn := prime_mod hp (by omega)
    have ha8 : a^2 % 13 = 8 := by omega
    rw [Nat.pow_mod] at ha8
    have := Nat.mod_lt a (by decide : 0 < 13)
    interval_cases (a % 13) <;> contradiction
  clear hz hz8
  have huv : u*v = 1 ∨ (u*v) % 8 = 7 ∨ (u*v) % 8 = 5 := by
    clear hw hN hmod z1
    rcases hu with h | ⟨h,hp⟩
    · rw [h, one_mul]
      rcases hv with h' | ⟨h',_⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inr (by omega))
    rcases hv with h' | ⟨h',hp'⟩
    · rw [h', mul_one]
      exact Or.inr (Or.inl (by omega))
    have hleft := prime_mod hp (by omega)
    have hright := prime_mod hp' (by omega)
    omega
  clear hu hv hx
  rw [z1, mul_one] at hN
  rw [hN] at hmod
  obtain ⟨ha,hb⟩ := pair huv (show w = 1 ∨ w % 8 = 3 by omega) hmod
  rw [hN, ha, hb, one_mul, one_mul]

end Yamamura.Research.TernaryFour
