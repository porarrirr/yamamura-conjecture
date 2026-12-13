import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Yamamura.Research.UpperDyadicCollisionFloor

/-- The cheap cost range can contain only one distinct prime with an odd
upper place, since each one's prime-power cost is at least 2n-1. -/
theorem two_costs_exceed_floor (n a b : ℕ) (hn : 49 ≤ n)
    (ha : 2*n-1 ≤ a) (hb : 2*n-1 ≤ b) : 16*n+1 < a*b := by
  have hna : n ≤ a := by omega
  have hnb : n ≤ b := by omega
  have hab : n*n ≤ a*b := Nat.mul_le_mul hna hnb
  nlinarith

/-- If the rational valuation parity is even but a probe is nontrivial,
both quadratic labels must have odd valuation. -/
theorem even_split_odd_labels (a b x y : ZMod 2) (h : a+b=0)
    (hmark : a*x+b*y=1) : a=1 ∧ b=1 ∧ x+y=1 := by
  decide +revert

/-- At a split candidate with cost exponent one, both positive upper
labels consume the only residual depth. There can be no lower contact. -/
theorem split_one_no_lower (a b x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : a+b+x+y = max (max a b) (max x y) + 1) : a=0 ∧ b=0 ∧ min x y=1 := by
  simp only [Nat.max_def, Nat.min_def] at *
  split at h <;> split at h <;> split at h <;> split <;> omega

/-- The degree-two residue factor counts even rational depth although
the sole upper label is odd; cost exponent one again excludes lower contact. -/
theorem inert_one_no_lower (a b : ℕ) (hb : 0 < b)
    (h : 2*(a+b) = max a b + 1) : a=0 ∧ b=1 := by
  simp only [Nat.max_def] at h
  split at h <;> omega

/-- Early split list. The p≡1 mod8 case would need k≡0 mod4;
k=4 is excluded together with k=1,7 by p≠3 and the capacity cut. -/
theorem cheap_split_k (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ 7)
    (h₃ : k % 3 ≠ 1) : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 := by omega

/-- Residue/sign classification for the split branch. Bits mark negative
signs. The q character of a split prime is its minus-one character. -/
theorem split_marker_table :
    List.map (fun k : ℕ => ((2*k+1)%8,
      ((2*k+1)%8 == 3 || (2*k+1)%8 == 5), (2*k+1)%4 == 3))
      [2,3,5,6] = [(5,true,false),(7,false,true),(3,true,true),(5,true,false)] := by
  decide

/-- The q character in the inert branch has the opposite minus-one sign;
k=2 costs (2q-1)(2q+1), never a prime power for q>1. -/
theorem inert_marker_table :
    List.map (fun k : ℕ => ((2*k-1)%8,
      ((2*k-1)%8 == 3 || (2*k-1)%8 == 5), (2*k-1)%4 == 1))
      [1,3,4,5,6,7,8] = [(1,false,true),(5,true,true),(7,false,false),
                        (1,false,true),(3,true,false),(5,true,true),(7,false,false)] := by
  decide

theorem inert_k2_factors (q : ℤ) : 4*q^2-1=(2*q-1)*(2*q+1) := by ring

/-- Odd scalar multiplication does not change the rational norm mod8,
but it changes the dyadic probe of each individual upper projection. -/
theorem raw_upper_norm_mod_eight (u : ZMod 8) (hu : u^2=1) :
    (5*u)*(5*u)=1 := by decide +revert

/-- Small possible higher-power n values are between consecutive squares. -/
theorem finite_non_squares :
    ([(31,5), (57,7), (2801,52), (133,11), (16105,126), (1948717,1395), (235794769,15355), (183,13), (30941,175), (5229043,2286), (883708281,29727), (149346699503,386454), (111,10), (157,12), (26521,162)] : List (ℕ × ℕ)).all
        (fun a => (a.2^2 < a.1) && (a.1 < (a.2+1)^2)) = true := by decide

end Yamamura.Research.UpperDyadicCollisionFloor
