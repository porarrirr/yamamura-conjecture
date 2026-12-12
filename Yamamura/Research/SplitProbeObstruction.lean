module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Yamamura.Research.SplitProbeObstruction

/-- The abstract row-space conclusion: if every linear combination of tests
    annihilating the pair rows also annihilates the target, the target is in
    the span of pair rows. In the application the field is ZMod 2. -/
theorem mem_span_of_all_test_combinations
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (rows : Set V) (target : V)
    (h : ∀ f : Module.Dual K V, (∀ a ∈ rows, f a = 0) → f target = 0) :
    target ∈ Submodule.span K rows := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq
      (W := Submodule.span K rows), Submodule.mem_dualCoannihilator]
  intro f hf
  rw [Submodule.mem_dualAnnihilator] at hf
  exact h f fun a ha => hf a (Submodule.subset_span ha)

/-- Terms surviving the determinant expansion modulo eight at a conductor.
    'halfPhi' is half its even degree. -/
theorem dyadic_coefficients (mu c3 halfPhi : ZMod 8) :
    1 + 2 * (4 * mu) + 4 * (c3 + 2 * mu) +
      4 * (8 * mu ^ 2 - 5 * mu - 3 * (2 * halfPhi)) =
    1 + 4 * (c3 + mu) := by
  calc
    _ = 1 + 4 * (c3 + mu) + 8 * (4 * mu ^ 2 - mu - 3 * halfPhi) := by ring
    _ = _ := by rw [show (8 : ZMod 8) = 0 by decide]; simp

/-- The two nonsquare dyadic conductor classes cancel in one radical pair. -/
theorem pair_of_fives : (5 : ZMod 8) * 5 = 1 := by decide +kernel

/-- Exact modular arithmetic for the synthetic split-prime rows. Test kinds
    0, 1, 2, and 3 are respectively 2, 1-z, 1+z, and -1. -/
def finiteTests : List (ℕ × ℕ) :=
  [(3,0),(57,0),(19,1),(3,1),(57,1),(171,2),(9,1),(171,3),(19,2)]

def finiteTestValue (p d z target kind : ℕ) : ℕ :=
  if d = target then
    match kind with
    | 0 => 2
    | 1 => (p + 1 - z) % p
    | 2 => (1 + z) % p
    | _ => p - 1
  else 1

def finitePairRow (p g d a e b : ℕ) : ℕ :=
  let z := Nat.powMod g (((p-1)/d)*a) p
  let w := Nat.powMod g (((p-1)/e)*b) p
  finiteTests.zipIdx.foldl (fun mask rec =>
    let x := finiteTestValue p d z rec.1.1 rec.1.2
    let y := finiteTestValue p e w rec.1.1 rec.1.2
    if Nat.powMod ((x*y) % p) ((p-1)/2) p = p-1 then mask + 2^rec.2
    else mask) 0

set_option maxRecDepth 5000 in
theorem finite_control_rows :
    finitePairRow 32491 2 3 1 9 2 = 9 ∧
    finitePairRow 71479 6 57 1 171 1 = 144 ∧
    finitePairRow 77977 5 19 3 19 1 = 4 ∧
    finitePairRow 162451 10 57 1 171 1 = 130 := by decide +kernel

theorem finite_control_xor :
    Nat.xor (Nat.xor 9 144) (Nat.xor 4 130) = 31 := by decide +kernel

end Yamamura.Research.SplitProbeObstruction
