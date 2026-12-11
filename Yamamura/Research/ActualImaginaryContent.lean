module

public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.GroupWithZero.Divisibility
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.ActualImaginaryContent

def re (k a b c d : ℤ) := a*c-k*b*d
def im (a b c d : ℤ) := a*d+b*c-b*d
def nm (k a b : ℤ) := a*a-a*b+k*b*b

theorem norm_mul (k a b c d : ℤ) :
    nm k (re k a b c d) (im a b c d) = nm k a b * nm k c d := by
  unfold nm re im
  ring

theorem recover_re (k a b c d : ℤ) :
    re k a b c d * (a-b) + k*b*im a b c d = nm k a b*c := by
  unfold re im nm
  ring

theorem recover_im (k a b c d : ℤ) :
    a*im a b c d - b*re k a b c d = nm k a b*d := by
  unfold re im nm
  ring

/-- The reverse implication uses only the lower factor's primitivity,
so it also detects truncated support for a raw upper factor. -/
theorem real_dvd_of_norm_im (k a b c d m : ℤ)
    (hL : ∃ u v : ℤ, u*a+v*b=1)
    (hN : m ∣ nm k a b) (hB : m ∣ im a b c d) :
    m ∣ re k a b c d := by
  have hb : m ∣ re k a b c d * b := by
    have he : re k a b c d * b = a*im a b c d - nm k a b*d := by
      rw [← recover_im k a b c d]
      ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_left hN _)
  have hab : m ∣ re k a b c d * (a-b) := by
    have he : re k a b c d * (a-b) = nm k a b*c - k*b*im a b c d := by
      rw [← recover_re k a b c d]
      ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_left hN _) (dvd_mul_of_dvd_right hB _)
  have ha : m ∣ re k a b c d * a := by
    have he : re k a b c d * a = re k a b c d * (a-b) + re k a b c d * b := by ring
    rw [he]
    exact dvd_add hab hb
  obtain ⟨u,v,H⟩ := hL
  have he : re k a b c d = u*(re k a b c d*a)+v*(re k a b c d*b) := by
    calc
      _ = re k a b c d * (u*a+v*b) := by rw [H,mul_one]
      _ = _ := by ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

/-- Exact divisibility-level cross-content formula, including nonunits
and the ramified case (no splitting hypothesis on the modulus). -/
theorem content_dvd_iff (k a b c d m : ℤ)
    (hL : ∃ u v : ℤ, u*a+v*b=1)
    (hU : ∃ u v : ℤ, u*c+v*d=1) :
    (m ∣ re k a b c d) ∧ (m ∣ im a b c d) ↔
      (m ∣ nm k a b) ∧ (m ∣ im a b c d) := by
  constructor
  · rintro ⟨hA,hB⟩
    have hc : m ∣ nm k a b*c := by
      rw [← recover_re k a b c d]
      exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_right hB _)
    have hd : m ∣ nm k a b*d := by
      rw [← recover_im k a b c d]
      exact dvd_sub (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_right hA _)
    obtain ⟨u,v,H⟩ := hU
    refine ⟨?_,hB⟩
    have he : nm k a b = u*(nm k a b*c)+v*(nm k a b*d) := by
      calc
        _ = nm k a b * (u*c+v*d) := by rw [H,mul_one]
        _ = _ := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right hd _)
  · rintro ⟨hN,hB⟩
    exact ⟨real_dvd_of_norm_im k a b c d m hL hN hB, hB⟩

/-- Without upper primitivity, this still measures every content
valuation up to the lower norm's valuation. -/
theorem raw_upper_truncated_gcd (k a b c d : ℤ)
    (hL : ∃ u v : ℤ, u*a+v*b=1) :
    Int.gcd (Int.gcd (re k a b c d) (im a b c d) : ℤ) (nm k a b) =
      Int.gcd (nm k a b) (im a b c d) := by
  apply Nat.dvd_antisymm
  · exact Int.ofNat_dvd.mp
      (Int.dvd_coe_gcd (Int.gcd_dvd_right ..)
        (dvd_trans (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)))
  · have HN : (Int.gcd (nm k a b) (im a b c d) : ℤ) ∣ nm k a b :=
      Int.gcd_dvd_left ..
    have HB : (Int.gcd (nm k a b) (im a b c d) : ℤ) ∣ im a b c d :=
      Int.gcd_dvd_right ..
    exact Int.ofNat_dvd.mp
      (Int.dvd_coe_gcd (Int.dvd_coe_gcd (real_dvd_of_norm_im k a b c d _ hL HN HB) HB) HN)

/-- A cross-content certificate needs only the lower norm and the
other factor's two residue coordinates, after primitization. -/
theorem cross_gcd (k a b c d : ℤ)
    (hL : ∃ u v : ℤ, u*a+v*b=1)
    (hU : ∃ u v : ℤ, u*c+v*d=1) :
    Int.gcd (re k a b c d) (im a b c d) =
      Int.gcd (nm k a b) (im a b c d) := by
  apply Nat.dvd_antisymm
  · have H := (content_dvd_iff k a b c d _ hL hU).mp
        ⟨Int.gcd_dvd_left .., Int.gcd_dvd_right ..⟩
    exact Int.ofNat_dvd.mp (Int.dvd_coe_gcd H.1 H.2)
  · have H := (content_dvd_iff k a b c d _ hL hU).mpr
        ⟨Int.gcd_dvd_left .., Int.gcd_dvd_right ..⟩
    exact Int.ofNat_dvd.mp (Int.dvd_coe_gcd H.1 H.2)

/-- The same two rational norms can give different opposite-label content. -/
theorem oriented_example :
    nm 2 3 2 = 11 ∧ nm 2 1 (-2) = 11 ∧
    Int.gcd (re 2 3 2 3 2) (im 3 2 3 2) = 1 ∧
    Int.gcd (re 2 3 2 1 (-2)) (im 3 2 1 (-2)) = 11 := by decide

/-- The exact lifted digits are nonzero and in the upper split sector. -/
theorem upper_private_digits :
    137303 = 22*79^2+1 ∧ 278891 = 10*167^2+1 ∧
    16883188789 = 137303*122963 ∧ 12748386501 = 278891*45711 ∧
    0 < 122963 ∧ 122963 < 137303 ∧ 0 < 45711 ∧ 45711 < 278891 := by decide

/-- Basic multiplication identity for one carry across x^q=y. -/
theorem projected_carry {R : Type*} [CommMonoid R] (x y : R) (q i : ℕ)
    (hi : i ≤ q) (h : x^q = y) : x^i * x^(q-i) = y := by
  rw [← pow_add, Nat.add_sub_of_le hi, h]

end Yamamura.Research.ActualImaginaryContent
