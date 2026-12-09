module

public import Yamamura.Research.BandExecutableCertificate
public import Yamamura.Research.BandResultantIntegration
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Yamamura.Research.BandExecutableExamples

open BandExecutableCertificate BandResultantCompression

/-- Binary power for kernel-evaluable residue certificates. -/
def binaryPow {M : Type*} [Monoid M] (x : M) (n : ℕ) : M :=
  Nat.binaryRec 1 (fun b _ y => if b then y*y*x else y*y) n

theorem binaryPow_eq {M : Type*} [Monoid M] (x : M) (n : ℕ) :
    binaryPow x n=x^n := by
  induction n using Nat.binaryRec' with
  | zero => simp [binaryPow]
  | bit b n hb ih =>
    have he : binaryPow x (n.bit b) =
        if b then binaryPow x n*binaryPow x n*x else binaryPow x n*binaryPow x n := by
      unfold binaryPow
      exact Nat.binaryRec_eq b n (Or.inr hb)
    rw [he,ih]
    cases b <;> simp [two_mul,pow_add,pow_succ]

theorem nonsquare_of_euler {p : ℕ} [Fact p.Prime] (hp : 3≤p)
    (a : ZMod p) (he : binaryPow a ((p-1)/2) = -1) :
    ¬ IsSquare a := by
  rintro ⟨x,hx⟩
  have hpr : p.Prime := Fact.out
  have hn1 : (1 : ZMod p) ≠ -1 := by
    intro hh
    have hh2 : (2 : ZMod p)=0 := by linear_combination hh
    change ((2:ℕ):ZMod p)=0 at hh2
    rw [ZMod.natCast_eq_zero_iff] at hh2
    have := Nat.le_of_dvd (by decide : 0<2) hh2
    omega
  have hx0 : x≠0 := by
    intro h
    rw [binaryPow_eq,hx,h,mul_zero,zero_pow (by omega)] at he
    exact one_ne_zero (neg_eq_zero.mp he.symm)
  obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
  have hhalf : 2*((p-1)/2)=p-1 := by omega
  rw [binaryPow_eq,hx,← pow_two,← pow_mul,hhalf,ZMod.pow_card_sub_one_eq_one hx0] at he
  exact hn1 he

theorem discr_nonsquare_of_evaluable_witness {p e n : ℕ} [Fact p.Prime]
    (hp : 3≤p) (he : 1≤e) (hlo : p^e≤n) (hhi : n<p^(e+1)) (hm : 2≤n/p^e)
    (hn : n%4=1)
    (hw : binaryPow ((n : ZMod p)*bandResidue p e n) ((p-1)/2)=-1) :
    ¬ IsSquare ((Yamamura.truncatedLog n).discr) := by
  have hpr : p.Prime := Fact.out
  have hmp : n/p^e<p := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hpr.pos _)]
    rwa [←pow_succ']
  apply discr_not_square_of_band_small (p := p) (e := e) hpr he hlo hhi hn
  dsimp only
  rw [← bandResidue_eq e n hm hmp]
  exact nonsquare_of_euler hp _ hw

section Controls
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem band_four_at_q7_p11 : bandResidue 11 1 49 = 1 := by decide +kernel

theorem band_three_at_q7_p13 : bandResidue 13 1 49 = 1 := by decide +kernel

/-- The known q=7 failure concerns the external root-scale search,
not the global conjecture: both possible residues are squares. -/
theorem root_scale_residue_square_at_49 (p : ℕ) [Fact p.Prime]
    (hp : 7<p) (hp' : p<14) :
    IsSquare ((49 : ZMod p) * bandResidue p 1 49) := by
  have hpr : p.Prime := Fact.out
  have he : p=11 ∨ p=13 := by
    interval_cases p <;> norm_num at *
  rcases he with rfl|rfl
  · refine ⟨(7 : ZMod 11),?_⟩
    rw [band_four_at_q7_p11]
    ring
  · refine ⟨(7 : ZMod 13),?_⟩
    rw [band_three_at_q7_p13]
    ring

theorem q29_root_scale (n : ℕ) (hn : n=29^2) :
    ¬ IsSquare ((Yamamura.truncatedLog n).discr) := by
  subst n
  apply discr_nonsquare_of_evaluable_witness (p := 41) (e := 1) <;> decide +kernel

end Controls

section Hard
local instance : Fact (Nat.Prime 12613171) := ⟨by norm_num⟩

/-- The first hard-quarter prime-square degree past the #250 root
prefix. This independently checks a different witness than #346:
p=12613171 in band three, rather than p=7109 at root scale. -/
theorem discr_nonsquare_7103_sq :
    ¬ IsSquare ((Yamamura.truncatedLog (7103^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := 12613171) (e := 1) <;> decide +kernel

theorem hard_quarter_7103_sq :
    6 * 2^25 ≤ 4*(7103:ℕ)^2 ∧ 4*(7103:ℕ)^2 < 7 * 2^25 ∧
      Nat.Prime 7103 ∧ 6001<7103 := by norm_num

end Hard

end Yamamura.Research.BandExecutableExamples
