module

public import Yamamura.Research.SignedEuclid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Locating the interval of negative Jacobi symbols -/

@[expose] public section
namespace Yamamura.Research.SignedEuclid

/-- When `plus` holds the denominator is 2^d+1. For the other test d must be odd. -/
def Allowed (d : ℕ) (plus : Bool) : Prop :=
  3 ≤ d ∧ (plus = true → 4 ≤ d) ∧ (plus = false → Odd d)

def modulus (d : ℕ) (plus : Bool) := if plus then 2^d+1 else 2^d-1

def probe (j : ℕ) (plus : Bool) := if plus then 2^j-1 else 2^j+1

def symbol (d : ℕ) (plus : Bool) (i : ℕ) :=
  jacobiSym (probe (2*i+1) plus) (modulus d plus)

private lemma short {d j : ℕ} {x y : ℤ} (h : (j:ℤ)*x = d*y+1)
    (lo : -(d:ℤ) < 2*x) (hi : 2*x < (d:ℤ))
    {a b : ℤ} (ha : (j:ℤ)*a = d*b+1)
    (low : -(d:ℤ) ≤ 2*a) (high : 2*a ≤ (d:ℤ)) : a = x ∧ b = y := by
  have e : a-x = (d:ℤ)*(b*x-y*a) := by
    have h₁ := congrArg (· * a) h
    have h₂ := congrArg (· * x) ha
    nlinarith
  have ea : a = x := by
    rcases lt_trichotomy (b*x-y*a) 0 with hl|he|hg
    · have := mul_le_mul_of_nonneg_left (show b*x-y*a ≤ -1 by omega) (Int.natCast_nonneg d)
      nlinarith
    · rw [he, mul_zero] at e; omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ b*x-y*a by omega) (Int.natCast_nonneg d)
      nlinarith
  subst a
  exact ⟨rfl, mul_left_cancel₀ (show (d:ℤ) ≠ 0 by omega) (by omega)⟩

private lemma unique {d j a b : ℕ} {x y : ℤ} (h : (j:ℤ)*x = d*y+1)
    (lo : -(d:ℤ) < 2*x) (hi : 2*x < (d:ℤ)) (ha : 2*a ≤ d)
    (he : j*a = d*b+1 ∨ d*b = j*a+1) :
    (a:ℤ)%2 = x%2 ∧ (b:ℤ)%2 = y%2 := by
  rcases he with he | he
  · have eq : (j:ℤ)*a = d*(b:ℤ)+1 := by exact_mod_cast he
    obtain ⟨rfl,rfl⟩ := short h lo hi eq (by omega) (by omega)
    exact ⟨rfl,rfl⟩
  · have eq : (d:ℤ)*b = j*(a:ℤ)+1 := by exact_mod_cast he
    obtain ⟨hx,hy⟩ := short h lo hi (a := -(a:ℤ)) (b := -(b:ℤ))
      (by nlinarith) (by omega) (by omega)
    omega

private lemma no_common {d j : ℕ} {x y : ℤ} (h : (j:ℤ)*x = d*y+1)
    {k : ℕ} (hk : 1 < k) (hd : k ∣ d) (hj : k ∣ j) : False := by
  have he : (k:ℤ) ∣ 1 := by
    apply (dvd_add_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) y)).mp
    rw [← h]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hj) x
  have : k ∣ 1 := by exact_mod_cast he
  have := Nat.dvd_one.mp this
  omega

theorem symbol_cases {d i : ℕ} {s : Bool} (hd : Allowed d s) :
    (symbol d s i = 1 ∧ ∃ k : ℕ, 1 < k ∧ k ∣ d ∧ k ∣ 2*i+1) ∨
    ∃ a b : ℕ, 2*a ≤ d ∧
      ((2*i+1)*a = d*b+1 ∨ d*b = (2*i+1)*a+1) ∧
      symbol d s i = if (if s then b else a)%2 = 0 then 1 else -1 := by
  have h := hd.1
  cases s
  · rcases minusExit (show 2 ≤ d by omega) (hd.2.2 rfl) (show 0 < 2*i+1 by omega) with
      ⟨hs,k,hk,hj,hkd⟩ | ⟨b,a,_,ha,he,hs⟩
    · exact Or.inl ⟨hs,k,hk,hkd,hj⟩
    · exact Or.inr ⟨a,b,ha,he,hs⟩
  rcases plusExit (show 2 ≤ d by omega) (show Odd (2*i+1) by rw [Nat.odd_iff]; omega) with
    he | ⟨a,b,ha,_,he,hs⟩
  · exact Or.inl he
  · exact Or.inr ⟨a,b,ha,he.symm,hs⟩

theorem at_common {d i k : ℕ} {s : Bool} (hd : Allowed d s) (hk : 1 < k)
    (hkd : k ∣ d) (hki : k ∣ 2*i+1) : symbol d s i = 1 := by
  rcases symbol_cases (i := i) hd with h|⟨a,b,_,he,_⟩
  · exact h.1
  have h₁ := dvd_mul_of_dvd_left hki a
  have h₂ := dvd_mul_of_dvd_left hkd b
  have hz : k ∣ 1 := by
    rcases he with he | he
    · exact (Nat.dvd_add_right h₂).mp (he ▸ h₁)
    · exact (Nat.dvd_add_right h₁).mp (he ▸ h₂)
  have := Nat.dvd_one.mp hz
  omega

theorem at_inverse {d i : ℕ} {s : Bool} (hd : Allowed d s) {x y : ℤ}
    (h : ((↑(2*i+1 : ℕ)):ℤ)*x = d*y+1)
    (lo : -(d:ℤ) < 2*x) (hi : 2*x < (d:ℤ)) :
    symbol d s i = if (if s then y else x)%2 = 0 then 1 else -1 := by
  rcases symbol_cases (i := i) hd with ⟨_,k,hk,hkd,hkj⟩|⟨a,b,ha,he,hs⟩
  · exact (no_common h hk hkd hkj).elim
  obtain ⟨hx,hy⟩ := unique h lo hi ha he
  rw [hs]
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    split <;> split <;> omega

theorem some_negative {d : ℕ} {s : Bool} (hd : Allowed d s) : ∃ i, symbol d s i = -1 := by
  have hh := hd.1
  cases s
  · exact ⟨0, (at_inverse hd (x := 1) (y := 0) (by simp) (by omega) (by omega)).trans
      (by decide)⟩
  have h4 := hd.2.1 rfl
  by_cases he : d % 2 = 0
  · refine ⟨(d-2)/2, (at_inverse hd (x := -1) (y := -1) ?_ (by omega)
      (by omega)).trans (by decide)⟩
    rw [mul_neg_one,mul_neg_one]; omega
  by_cases h : d % 4 = 1
  · refine ⟨d/4, (at_inverse hd (x := 2) (y := 1) ?_ (by omega)
      (by omega)).trans (by decide)⟩
    rw [mul_one]; omega
  refine ⟨d/4, (at_inverse hd (x := -2) (y := -1) ?_ (by omega)
    (by omega)).trans (by decide)⟩
  rw [mul_neg_one]; omega


/-- With r dividing c, inversion of 1 + 2ci is linear modulo cr.
The parity of the nearest multiple of cr determines the sign. -/
private lemma nearest {c r i : ℕ} {s : Bool} (hd : Allowed (c*r) s) (h : r ∣ c)
    (w : ℤ) (lo : -((c:ℤ)*r) < 2*(1-2*c*i+w*(c:ℤ)*r))
    (hi : 2*(1-2*c*i+w*(c:ℤ)*r) < (c:ℤ)*r) :
    symbol (c*r) s (c*i) = if (if s then w else 1+w)%2 = 0 then 1 else -1 := by
  obtain ⟨u,hu⟩ := h
  let x : ℤ := 1-2*c*i+w*(c:ℤ)*r
  let y : ℤ := w*(2*c*i+1)-4*u*(i:ℤ)^2
  have he : ((↑(2*(c*i)+1 : ℕ)):ℤ)*x = (↑(c*r : ℕ):ℤ)*y+1 := by
    unfold x y
    rw [hu]; push_cast; ring
  rw [at_inverse hd he (by push_cast; exact lo) (by push_cast; exact hi)]
  have hy : y % 2 = w % 2 := by
    have : y = w+2*(w*c*i-2*u*(i:ℤ)^2) := by unfold y; ring
    omega
  cases s
  · have ho : ((↑(c*r : ℕ):ℤ))%2 = 1 := by have := Nat.odd_iff.mp (hd.2.2 rfl); omega
    obtain ⟨k,hk⟩ : ∃ k : ℤ, (c:ℤ)*r = 2*k+1 := by
      push_cast at ho
      exact ⟨((c:ℤ)*r)/2, by omega⟩
    have hx : x = 1+w+2*(w*k-(c:ℤ)*i) := by
      unfold x; rw [mul_assoc w, hk]; ring
    simp only [Bool.false_eq_true, ite_false]
    split <;> split <;> omega
  simp only [ite_true, hy]

theorem interval {c r i : ℕ} {s : Bool} (hd : Allowed (c*r) s) (h : r ∣ c)
    (hr : 3 ≤ r) (ho : Odd r) (hi : i < r) :
    symbol (c*r) s (c*i) =
      if r < 4*i ∧ 4*i < 3*r then (if s then -1 else 1) else (if s then 1 else -1) := by
  have cp : 0 < c := Nat.pos_of_mul_pos_right (by have := hd.1; omega : 0 < c*r)
  have hc : 3 ≤ c := hr.trans (Nat.le_of_dvd cp h)
  have hor := Nat.odd_iff.mp ho
  have hp : (3:ℤ) ≤ c := by omega
  have hr' : (3:ℤ) ≤ r := by omega
  have hi' : (i:ℤ) < r := by omega
  by_cases hl : 4*i < r
  · have := mul_le_mul_of_nonneg_left (show (4:ℤ)*i+1 ≤ r by omega) (Int.natCast_nonneg c)
    rw [ite_eq_right (by omega), nearest hd h 0 (by nlinarith) (by nlinarith)]
    cases s <;> decide
  by_cases hu : 4*i < 3*r
  · have := mul_le_mul_of_nonneg_left (show (r:ℤ)+1 ≤ 4*i by omega) (Int.natCast_nonneg c)
    have := mul_le_mul_of_nonneg_left (show (4:ℤ)*i+1 ≤ 3*r by omega) (Int.natCast_nonneg c)
    rw [ite_eq_left (by omega), nearest hd h 1 (by nlinarith) (by nlinarith)]
    cases s <;> decide
  have := mul_le_mul_of_nonneg_left (show (3:ℤ)*r+1 ≤ 4*i by omega) (Int.natCast_nonneg c)
  have := mul_le_mul_of_nonneg_left hi'.le (Int.natCast_nonneg c)
  rw [ite_eq_right (by omega), nearest hd h 2 (by nlinarith) (by nlinarith)]
  cases s <;> decide

end Yamamura.Research.SignedEuclid
