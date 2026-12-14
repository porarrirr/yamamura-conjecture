-- Modified in 2026 for Yamamura: Lean 4.36 compatibility and import relocation.
-- Source: https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/ThmE/GammaFactsChiProof.lean
-- License and attribution: Yamamura/Research/WeilSource/{LICENSE,NOTICE}.
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/GammaFactsChiProof.lean — H-Γ(χ) as a theorem.
The nine fields of `ThmE.GammaFactsChi κ q` for
  μ_χ(τ) := (1/2π)[log(q/π) + Re ψ(1/4 + κ/2 + iτ/2)],   κ ≤ 1, q ≥ 1,
proved from the abscissa-parametrized digamma toolkit (Zeta23/GammaFacts/Mu.lean:
re_digamma_vertical / re_digamma_mono at any a ∈ (0,1)), the complex Stirling theorem for ψ
(Zeta23/GammaFacts/StirlingVert.lean), the trigamma series (Zeta23/Analytic/Stirling.lean) and the
FTC computations of Zeta23/GammaFacts/IntMu.lean re-run with log(qτ/2π) in place of log(τ/2π).
Key remark: in the Stirling field the conductor constant cancels:
  μ_χ(τ) − (1/2π)log(q|τ|/2π) = (1/2π)[Re ψ(a + iτ/2) − log(|τ|/2)],  a := 1/4 + κ/2 ∈ {1/4, 3/4},
so the ζ proof applies verbatim at abscissa a.
-/
import Yamamura.Research.WeilSource.ThmE.HypothesesCore
import Yamamura.Research.WeilSource.GammaFacts.MuCore
import Yamamura.Research.WeilSource.WeilEF.GammaRBracketCore

set_option maxHeartbeats 1800000

noncomputable section

namespace Zeta23
namespace ThmE
namespace GammaChi

open Complex MeasureTheory intervalIntegral

variable {κ q : ℕ}

/-- the abscissa `a := 1/4 + κ/2`. -/
def absc (κ : ℕ) : ℝ := 1 / 4 + (κ : ℝ) / 2

theorem absc_pos (κ : ℕ) : 0 < absc κ := by unfold absc; positivity

theorem absc_lt_one (hκ : κ ≤ 1) : absc κ < 1 := by
  unfold absc
  have : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  linarith

theorem quarter_le_absc (κ : ℕ) : 1 / 4 ≤ absc κ := by
  unfold absc; have : (0:ℝ) ≤ (κ : ℝ) / 2 := by positivity
  linarith

/-- `μ_χ(τ) = (1/2π)·Re ψ(a + i·τ/2) + (1/2π)·log(q/π)`. -/
theorem muq_eq (κ q : ℕ) (τ : ℝ) :
    muq κ q τ = (1 / (2 * Real.pi))
        * (Complex.digamma (((absc κ : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
      + (1 / (2 * Real.pi)) * Real.log (q / Real.pi) := by
  unfold muq absc
  have e : (1 : ℂ) / 4 + (κ : ℂ) / 2 + Complex.I * τ / 2
      = (((1 / 4 + (κ : ℝ) / 2 : ℝ)) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]; ring

theorem arg_mem (hκ : κ ≤ 1) (t : ℝ) :
    ((absc κ : ℝ) : ℂ) + Complex.I * (t : ℂ) ∈ Complex.integerComplement :=
  MuFields.abscissa_mem (absc_pos κ) (absc_lt_one hκ) t

end GammaChi
end ThmE
end Zeta23
