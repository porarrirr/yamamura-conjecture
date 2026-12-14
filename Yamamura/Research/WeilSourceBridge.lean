import Yamamura.Research.WeilArch
import Yamamura.Research.WeilSource.WeilEF.MainCore
import Yamamura.Research.WeilSource.ThmE.MainChiCore

/-! The C² explicit formula from the checked Lean 4.36 source port. No GRH proof is imported here.
The unconditional formula and the two remaining assumptions are distinguished below. -/

namespace Yamamura.Research.WeilNormalization

theorem zetaIdentity436port : ZetaIdentity :=
  Zeta23.WeilEF.EF_lit_zetaZeroConfig

theorem primitiveIdentity436port : PrimitiveIdentity := by
  intro d _ χ hd hχ
  exact Zeta23.ThmE.EF_lit_chi_L hd hχ

theorem compactWeil436port : CubicTest.CompactWeil :=
  compactWeil zetaIdentity436port primitiveIdentity436port

/-- Exact statement of the separate #258 DirichletLZerosOnLine, without its proof. -/
theorem zeroLocationShape436port : QuadraticCharacters.ZerosOnLine =
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) := rfl

theorem symmetric_nonsquare436port (h : QuadraticCharacters.ZerosOnLine)
    {n : ℕ} (hn : 0 < n) (hn' : ¬ IsSquare n) : GlobalReduction.Symmetric n :=
  CubicReduction.symmetric_nonsquare h compactWeil436port hn hn'

theorem conjecture_iff_odd436port (h : QuadraticCharacters.ZerosOnLine) :
    Yamamura.conjecture ↔
      ∀ m : ℕ, OddSquare.Residual m → ¬ IsSquare (truncatedLog (m^2)).discr :=
  CubicReduction.conjecture_iff_odd h compactWeil436port

theorem conjecture_of_zeros_and_conductor436port (h : QuadraticCharacters.ZerosOnLine)
    (hW : OddSquare.ResidualWitness) : Yamamura.conjecture :=
  CubicReduction.conjecture_of_formula_and_conductor h compactWeil436port hW

/-- Every positive degree except the squares of the explicitly defined residual
roots. The excluded condition does not mention a discriminant or Galois group. -/
theorem symmetric_outside_residual436port (h : QuadraticCharacters.ZerosOnLine)
    {n : ℕ} (hn : 0 < n) (hex : ∀ m : ℕ, OddSquare.Residual m → n ≠ m^2) :
    GlobalReduction.Symmetric n := by
  by_cases h8 : 8 ≤ n
  · by_cases hs : IsSquare n
    · obtain ⟨m, hm⟩ := hs
      rw [← pow_two] at hm
      subst n
      rcases Nat.even_or_odd m with he | ho
      · exact GlobalReduction.symmetric_even_square (by nlinarith) he
      have hm3 : 3 ≤ m := by nlinarith
      have hm1 := Nat.odd_iff.mp ho
      by_cases hu : m < 1284239
      · exact OddSquare.symmetric_prefix hm3 hu hm1
      apply (OddSquare.galois_iff hm3).mpr
      by_cases hq : OddSquare.ThirdQuarter m
      · by_cases hd : ∃ p, OddSquare.Detects m p
        · obtain ⟨_, hp⟩ := hd
          exact hp.nonsquare hm1
        exact (hex m ⟨le_of_not_gt hu, hm1, hq, not_exists.mp hd⟩ rfl).elim
      exact OddSquare.outside hm3 hm1 hq
    exact symmetric_nonsquare436port h hn hs
  exact SmallGalois.symmetric hn (by omega)

/-- The exact degree range in issue #872, with the sole analytic premise explicit. -/
theorem symmetric_except_odd_squares436port (h : QuadraticCharacters.ZerosOnLine)
    {n : ℕ} (hn : 0 < n) (hex : ∀ m : ℕ, 3 ≤ m → m % 2 = 1 → n ≠ m^2) :
    GlobalReduction.Symmetric n :=
  symmetric_outside_residual436port h hn
    (fun m hm => hex m (le_trans (by decide) hm.1) hm.2.1)

end Yamamura.Research.WeilNormalization
