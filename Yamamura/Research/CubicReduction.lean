module

public import Yamamura.Research.CubicWeil
public import Yamamura.Research.GlobalReduction
import all Yamamura.Research.EffectiveGrhNonsquare
import all Yamamura.Research.GlobalReduction
import all Yamamura.Target

/-! # Replacing the two unsmoothed estimates by the Weil identity for compact C² tests

The unresolved analytic inputs here are `ZerosOnLine` (matching the separate
external theorem) and `CompactWeil`. The remaining odd-square
arithmetic is not a consequence of these hypotheses.
-/

@[expose] public section

namespace Yamamura.Research.CubicReduction

open Real QuadraticCharacters NonsquareSmoothUpper CubicTest EffectiveGrhNonsquare
  GlobalReduction

theorem exists_nonsplit (hz : ZerosOnLine) (hw : CompactWeil)
    {d n : ℕ} (hd : 1 < d) (hs : Squarefree d) (h4 : d % 4 = 1)
    (hdn : d ≤ n) (hn : 48400 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < 2*p ∧ p < n ∧ jacobiSym (p : ℤ) d ≠ 1 := by
  by_contra! h
  have hu := mass_le_log (show 0 < n by omega) h
  have hl := mass_lower hz hw hd hs h4 hdn
  linarith [cutoff (n : ℝ) (by exact_mod_cast hn)]

/-- No new estimate for an unsmoothed summatory function is assumed. -/
theorem large_witness (hz : ZerosOnLine) (hw : CompactWeil)
    {n : ℕ} (hn : 48400 ≤ n) (h4 : n % 4 = 1) (hns : ¬ IsSquare n) :
    ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧ ¬ IsSquare (n : ZMod p) := by
  obtain ⟨d,t,hndt,hs,hd,hd4,hdn⟩ := exists_squarefree_part_mod_four h4 hns
  obtain ⟨p,hp,hl,hu,hj⟩ := exists_nonsplit hz hw hd hs hd4 hdn hn
  have hgt : n / 2 < p := by omega
  have hp2 : p ≠ 2 := by omega
  have hndvd : ¬ p ∣ n := not_dvd_of_gt_half_lt hp hgt hu
  have hddvd : ¬ p ∣ d := fun h => hndvd (hndt ▸ dvd_mul_of_dvd_left h _)
  have htdvd : ¬ p ∣ t := fun h => hndvd (hndt ▸ dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,hgt,hu,fun hsq => hj ?_⟩
  have hsq_d : IsSquare (d : ZMod p) := isSquare_of_mul_sq_zmod htdvd (hndt ▸ hsq)
  have hd0 : ((d : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact hddvd
  rw [← kronecker_eq_jacobi hd hd4 p, kroneckerQuad_prime_eq_legendreSym hp hp2]
  exact (legendreSym.eq_one_iff p hd0).mpr (by simpa using hsq_d)

theorem no_nonsquare_residual (hz : ZerosOnLine) (hw : CompactWeil) {n : ℕ} :
    ¬ NonsquareResidual n := by
  rintro ⟨hn,h4,_,hns,_,h1,_⟩
  obtain ⟨p,hp,hl,hu,hnsq⟩ := large_witness hz hw (by omega) h4 hns
  exact hnsq ((h1 p 1 hp le_rfl (by simpa using hu.le)
    (by rw [pow_one]; omega)).2 (not_dvd_of_gt_half_lt hp hl hu))

theorem symmetric_nonsquare (hz : ZerosOnLine) (hw : CompactWeil)
    {n : ℕ} (hn : 0 < n) (hns : ¬ IsSquare n) : Symmetric n :=
  symmetric_nonsquare_outside hn hns (no_nonsquare_residual hz hw)

theorem conjecture_iff_odd (hz : ZerosOnLine) (hw : CompactWeil) :
    Yamamura.conjecture ↔
      ∀ m : ℕ, OddSquare.Residual m → ¬ IsSquare (truncatedLog (m^2)).discr := by
  rw [conjecture_iff_residuals]
  exact ⟨And.right, fun h => ⟨fun _ hr => (no_nonsquare_residual hz hw hr).elim, h⟩⟩

theorem conjecture_of_formula_and_conductor (hz : ZerosOnLine)
    (hw : CompactWeil) (hW : OddSquare.ResidualWitness) : Yamamura.conjecture :=
  (conjecture_iff_odd hz hw).mpr
    (OddSquare.symmetric_iff_residual.mp (OddSquare.symmetric_of_conductor_witness hW))

end Yamamura.Research.CubicReduction
