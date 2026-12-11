module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Ring.Int.Parity

public section

namespace Yamamura.Research.RamifiedNineteenBandSix

def H : List ℕ := [0,1,10,13,5,4,16]
def A : List ℕ := [1,15,1]
def B : List ℕ := [6,8,9,1]

/-- Coefficients of H_6 = 16 X (X²+15X+1)(X³+9X²+8X+6) mod 19. -/
theorem band_six_factor_coefficients :
    ∀ k : Fin 7, H[k.val]! =
      (List.range 3 |>.foldl (fun z i =>
        z + if i+1 ≤ k.val then 16*A[i]!*B[k.val-i-1]! else 0) 0) % 19 := by
  decide

def first : ℕ := 103288318225
def second : ℕ := 103655022025

/-- The two examples have the same first two digits and wild exponent,
but opposite angular squareclasses. -/
theorem strict_examples :
    first = (19*16915)^2 ∧ second = (19*16945)^2 ∧
    6*2^36 ≤ 4*first ∧ 4*first < 7*2^36 ∧
    6*2^36 ≤ 4*second ∧ 4*second < 7*2^36 ∧
    first/19^7=115 ∧ second/19^7=115 ∧
    16915^2%6858=1465 ∧ 16945^2%6858=2281 ∧
    (9*4*13)%19=12 ∧ (9*15*13)%19=7 ∧
    (¬ ∃ x : Fin 19, x.val^2%19=12) ∧
    (∃ x : Fin 19, x.val^2%19=7) := by
  decide

/-- Parity input for the ramified valuation law: at odd `n` the valuation
    `J − (e+J)(n−1) + 2·19^J` is even exactly when `J` is even, because the
    complementary contribution `(e+J)(n−1)` and the deposit `2·19^J` are both
    even.  This is the arithmetic behind the even discriminant valuation of
    the singular fifth-root orbit. -/
theorem disc_valuation_parity (n e J : ℕ) (hn : Odd n) :
    Even ((J : ℤ) - (e + J : ℤ) * ((n : ℤ) - 1) + 2 * 19 ^ J) ↔ Even (J : ℤ) := by
  obtain ⟨k, hk⟩ := hn
  have hnz : (n : ℤ) - 1 = 2 * k := by
    have h1 : (n : ℤ) = 2 * k + 1 := by exact_mod_cast hk
    omega
  have hrewrite : (J : ℤ) - (e + J : ℤ) * ((n : ℤ) - 1) + 2 * 19 ^ J =
      (J : ℤ) - 2 * ((e + J : ℤ) * k - 19 ^ J) := by
    rw [hnz]
    ring
  rw [hrewrite]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m + ((e + J : ℤ) * k - 19 ^ J), ?_⟩
    omega
  · rintro ⟨m, hm⟩
    refine ⟨m - ((e + J : ℤ) * k - 19 ^ J), ?_⟩
    omega

/-- Multiplicative squareclass input: a nonsquare times a nonzero square is
    never a square.  This is the angular-class transfer behind the opposite
    squareclasses of the same-prefix families. -/
theorem nonsquare_mul_square {F : Type*} [Field F] {a b : F}
    (ha : ¬ IsSquare a) (hb : IsSquare b) (hb0 : b ≠ 0) : ¬ IsSquare (a * b) := by
  rintro ⟨d, hd⟩
  rcases hb with ⟨c, hc⟩
  subst hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hb0
  have hd2 : a * (c * c) = d * d := hd
  apply ha
  use d / c
  have hcc : c * c ≠ 0 := mul_ne_zero hc0 hc0
  rw [div_mul_div_comm, ← hd2]
  exact (mul_div_cancel_right₀ a hcc).symm

end Yamamura.Research.RamifiedNineteenBandSix
