-- Modified in 2026 for Yamamura: Lean 4.36 compatibility and import relocation.
-- Source: https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/ThmE/EFLitChi.lean
-- License and attribution: Yamamura/Research/WeilSource/{LICENSE,NOTICE}.
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/EFLitChi.lean — the literature-form explicit formula for L(s,χ)
(primitive χ mod q > 1) and its bridge to ExplicitFormulaPaperChi.

The paper does not display the χ-EF ([thm:E] proof (i),
§8.2, says only "the derivation of Appendix A applies to [IK04, Theorem 5.12] for
L(s,χ)"); literatureRHSchi below is a transcription of IK04-Thm-5.12-for-L(s,χ), with
the χ/conj(χ) leg assignment forced by the paper's ν-side display P_{X,χ} (§8.2).

Conventions: h := paperFT k (h(z) = ∫k(u)e^{izu}du); κ = (1−χ(−1))/2; no pole terms (Λ(s,χ)
entire for primitive χ, q > 1); coefficients c n = (coeff χ) n (the character values ℕ → ℂ).
-/
import Yamamura.Research.WeilSource.ThmE.HypothesesCore
import Yamamura.Research.WeilSource.ExplicitFormulaCore
import Yamamura.Research.WeilSource.ExplicitFormula.BridgeCore

set_option maxHeartbeats 1800000

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Real Set Complex
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace ThmE



/-- Right-hand side of the literature explicit formula for L(s,χ), primitive χ mod q > 1
(IK04 Thm 5.12 specialised; transcription — see file header):
  −Σ_{n≥1} (Λ(n)/√n)(c(n) k(log n) + conj(c(n)) k(−log n))
    + (1/2π)∫_ℝ h(r)·[Re ψ(1/4 + κ/2 + ir/2) + log(q/π)] dr. -/
def literatureRHSchi (κ q : ℕ) (c : ℕ → ℂ) (k : ℝ → ℂ) : ℂ :=
  - ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (c n * k (Real.log n) + (starRingEnd ℂ) (c n) * k (-Real.log n))
  + (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r
      * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re + Real.log (q / π) : ℝ)) : ℂ)

/-- **H-EF(χ), literature form**: for every k ∈ C_c²(ℝ), the zero sum converges absolutely and
  Σ_ρ m_ρ h(γ_ρ) = literatureRHSchi. -/
def EF_lit_chi (κ q : ℕ) (c : ℕ → ℂ) (Z : ZeroConfig) : Prop :=
  ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ)) ∧
    ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ) = literatureRHSchi κ q c k


end ThmE
end Zeta23
