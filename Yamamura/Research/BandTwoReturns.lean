module

public import Yamamura.Research.BandTwoCofactorExamples
import Mathlib.Order.Interval.Finset.Nat

/-! # Recurrence of detected towers in the strict third quarter

No irrational-rotation or prime-distribution result is used. For each prescribed
stride K, two of C+1 normalized powers lie in the same one of C bins.
-/

public section
namespace Yamamura.Research.OddSquare.Cofactor

private def bin (C x : ℕ) := C * x / 2 ^ Nat.log 2 x

private theorem bin_range {C x : ℕ} (hc : 0 < C) (hx : 0 < x) :
    C ≤ bin C x ∧ bin C x < C + C := by
  have hp : 0 < 2 ^ Nat.log 2 x := by positivity
  unfold bin
  constructor
  · exact (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_le_mul_left C (Nat.pow_log_le_self _ hx.ne'))
  · apply (Nat.div_lt_iff_lt_mul hp).mpr
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    rw [pow_succ] at h
    exact (Nat.mul_lt_mul_of_pos_left h hc).trans_eq (by ring)

private theorem bin_compare {C x y : ℕ} (hc : 0 < C) (hx : 0 < x)
    (he : bin C x = bin C y) :
    C * y * 2 ^ Nat.log 2 x < (C + 1) * x * 2 ^ Nat.log 2 y := by
  let q := bin C x
  have hq : C ≤ q := (bin_range hc hx).1
  have hq0 := hc.trans_le hq
  have h1 : q * 2 ^ Nat.log 2 x ≤ C * x :=
    (Nat.le_div_iff_mul_le (by positivity)).mp le_rfl
  have h2 : C * y < (q + 1) * 2 ^ Nat.log 2 y :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (show bin C y < q + 1 from he ▸ Nat.lt_succ_self _)
  apply (Nat.mul_lt_mul_left hq0).mp
  calc
    _ = C * y * (q * 2 ^ Nat.log 2 x) := by ring
    _ < (q + 1) * 2 ^ Nat.log 2 y * (q * 2 ^ Nat.log 2 x) :=
      Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    _ ≤ (q + 1) * 2 ^ Nat.log 2 y * (C * x) := Nat.mul_le_mul_left _ h1
    _ = ((q + 1) * C) * (x * 2 ^ Nat.log 2 y) := by ring
    _ ≤ (q * (C + 1)) * (x * 2 ^ Nat.log 2 y) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

private theorem close_power {C P : ℕ} (hc : 0 < C) (hp : 0 < P) :
    ∃ d, 0 < d ∧ d ≤ C ∧ ∃ h, C * 2 ^ h < (C + 1) * P ^ d ∧
      C * P ^ d < (C + 1) * 2 ^ h := by
  obtain ⟨i, hi, j, hj, hn, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (C + 1)) (t := Finset.Ico C (C + C))
      (f := fun i ↦ bin C (P ^ i)) (by simp)
      (fun _ _ ↦ Finset.mem_Ico.mpr (bin_range hc (pow_pos hp _)))
  obtain ⟨i, j, hij, hjc, hbin⟩ :
      ∃ i j, i < j ∧ j ≤ C ∧ bin C (P ^ i) = bin C (P ^ j) := by
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hn with hl | hg
    · exact ⟨i, j, hl, by omega, he⟩
    · exact ⟨j, i, hg, by omega, he.symm⟩
  let h := Nat.log 2 (P ^ j) - Nat.log 2 (P ^ i)
  have hlog : Nat.log 2 (P ^ j) = h + Nat.log 2 (P ^ i) :=
    (Nat.sub_add_cancel (Nat.log_mono_right (Nat.pow_le_pow_right hp hij.le))).symm
  have hsplit : P ^ j = P ^ (j - i) * P ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hij.le]
  have htw : 2 ^ Nat.log 2 (P ^ j) = 2 ^ h * 2 ^ Nat.log 2 (P ^ i) := by
    rw [hlog, pow_add]
  have h1 := bin_compare hc (pow_pos hp j) hbin.symm
  have h2 := bin_compare hc (pow_pos hp i) hbin
  rw [htw, hsplit] at h1 h2
  have hpos : 0 < P ^ i * 2 ^ Nat.log 2 (P ^ i) := by positivity
  refine ⟨j - i, by omega, by omega, h, ?_, ?_⟩
  · apply (Nat.mul_lt_mul_right hpos).mp
    convert h1 using 1 <;> ring
  · apply (Nat.mul_lt_mul_right hpos).mp
    convert h2 using 1 <;> ring

private theorem window {n b C a h : ℕ} (hc : 0 < C) (hn : 0 < n)
    (hl : 6 * 2 ^ b * (C + 1) ≤ C * n) (hu : n * (C + 1) ≤ C * (7 * 2 ^ b))
    (ha : C * 2 ^ h < (C + 1) * a) (hb : C * a < (C + 1) * 2 ^ h) :
    6 * 2 ^ (b + h) < n * a ∧ n * a < 7 * 2 ^ (b + h) := by
  rw [pow_add]
  constructor
  · apply (Nat.mul_lt_mul_left hc).mp
    calc
      _ = 6 * 2 ^ b * (C * 2 ^ h) := by ring
      _ < 6 * 2 ^ b * ((C + 1) * a) := Nat.mul_lt_mul_of_pos_left ha (by positivity)
      _ = 6 * 2 ^ b * (C + 1) * a := by ring
      _ ≤ C * n * a := Nat.mul_le_mul_right _ hl
      _ = _ := by ring
  · apply (Nat.mul_lt_mul_left hc).mp
    calc
      _ = n * (C * a) := by ring
      _ < n * ((C + 1) * 2 ^ h) := Nat.mul_lt_mul_of_pos_left hb hn
      _ = n * (C + 1) * 2 ^ h := by ring
      _ ≤ C * (7 * 2 ^ b) * 2 ^ h := Nat.mul_le_mul_right _ hu
      _ = _ := by ring

private theorem in_quarter {x b : ℕ} (hl : 6 * 2 ^ b < x ^ 2) (hu : x ^ 2 < 7 * 2 ^ b) :
    ThirdQuarter x := by
  have he : Nat.log 2 (x ^ 2) = b + 2 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_add]
      omega
    · rw [Nat.add_assoc, pow_add]
      omega
  unfold ThirdQuarter
  rw [he, Nat.add_sub_cancel]
  have hpos : 0 < 2 ^ b := by positivity
  have hlo := (Nat.le_div_iff_mul_le hpos).mpr hl.le
  have hhi := (Nat.div_lt_iff_lt_mul hpos).mpr hu
  omega

/-- A bounded positive multiple of *every* stride K returns to the third
quarter, still with the same detector prime. -/
def Returns (m p C : ℕ) : Prop :=
  ∀ K : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ C ∧ Certified (m * p ^ (K * d)) p

theorem Certified.returns_of_margin {m p C b : ℕ}
    (hm : Certified m p) (hc : 0 < C)
    (hl : 6 * 2 ^ b * (C + 1) ≤ C * m ^ 2)
    (hu : m ^ 2 * (C + 1) ≤ C * (7 * 2 ^ b)) : Returns m p C := by
  intro K
  obtain ⟨hm, ho, _, hd⟩ := hm
  have hp := hd.1.pos
  have hpodd := hd.1.odd_of_ne_two (by have := hd.2.1; omega)
  obtain ⟨d, h0, hdc, h, ha, hb⟩ := close_power hc (show 0 < (p ^ K) ^ 2 by positivity)
  refine ⟨d, h0, hdc, hm.trans (Nat.le_mul_of_pos_right _ (pow_pos hp _)),
    Nat.odd_iff.mp ((Nat.odd_iff.mpr ho).mul hpodd.pow), ?_, hd.inflate _⟩
  have hw := window hc (by positivity) hl hu ha hb
  rw [← pow_mul, mul_comm 2 d, pow_mul (p ^ K), ← pow_mul p K, ← mul_pow] at hw
  exact in_quarter hw.1 hw.2

/-- The integral endpoint margins always allow C = m² when m is odd. -/
theorem Certified.returns {m p : ℕ} (h : Certified m p) : Returns m p (m ^ 2) := by
  let b := Nat.log 2 (m ^ 2) - 2
  have hq : m ^ 2 / 2 ^ b = 6 := h.2.2.1
  have hpos : 0 < 2 ^ b := by positivity
  have hlo := (Nat.le_div_iff_mul_le hpos).mp hq.ge
  have hhi : m ^ 2 < 7 * 2 ^ b := (Nat.div_lt_iff_lt_mul hpos).mp (by omega)
  have hodd := Nat.odd_iff.mp ((Nat.odd_iff.mpr h.2.1).pow (n := 2))
  have hstrict : 6 * 2 ^ b + 1 ≤ m ^ 2 := by omega
  apply h.returns_of_margin (b := b) (by omega)
  · nlinarith [Nat.mul_le_mul_left (m ^ 2) hstrict]
  · exact Nat.mul_le_mul_left _ hhi

theorem returns4 : Returns root4 449 100 :=
  certified4.returns_of_margin (b := 3558) (by decide) (by decide +kernel) (by decide +kernel)

theorem returns3 : Returns root3 199 23 :=
  certified3.returns_of_margin (b := 1755) (by decide) (by decide +kernel) (by decide +kernel)

theorem returns5 : Returns root5 31151 269 :=
  certified5.returns_of_margin (b := 1536) (by decide) (by decide +kernel) (by decide +kernel)

theorem returns7 : Returns root7 104231 822 :=
  certified7.returns_of_margin (b := 1599) (by decide) (by decide +kernel) (by decide +kernel)

theorem returns11 : Returns root11 59068571 17 :=
  certified11.returns_of_margin (b := 1625) (by decide) (by decide +kernel) (by decide +kernel)

end Yamamura.Research.OddSquare.Cofactor
