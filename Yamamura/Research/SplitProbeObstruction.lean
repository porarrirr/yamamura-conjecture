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
  [(3,0),(57,0),(19,1),(3,1),(57,1),(171,2),(9,1),(171,3),(19,2),(0,1)]

def finiteTestValue (p d z target kind : ℕ) : ℕ :=
  if target = 0 ∨ d = target then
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
    finitePairRow 32491 2 3 1 9 2 = 521 ∧
    finitePairRow 71479 6 57 1 171 1 = 656 ∧
    finitePairRow 77977 5 19 3 19 1 = 516 ∧
    finitePairRow 162451 10 57 1 171 4 = 130 := by decide +kernel

theorem finite_control_xor :
    Nat.xor (Nat.xor 521 656) (Nat.xor 516 130) = 543 := by decide +kernel

/-- A third unit provides square determinant without changing the valuations
    at either of the two marked split places. -/
theorem square_compensation {K : Type*} [Field K] (p u : K) (hu : u ≠ 0) :
    p * (p * u) * u⁻¹ = p ^ 2 := by
  field_simp

/-- The elementary symmetric sum of degree two, in list order. -/
def pairSum : List (ZMod 8) → ZMod 8
  | [] => 0
  | a :: as => a * as.sum + pairSum as

/-- Full determinant-of-product expansion, including the cross terms at 2. -/
theorem dyadic_unit_product (entries : List (ZMod 8 × ZMod 8)) :
    (entries.map (fun x => 1 + 2*x.1 + 4*x.2)).prod =
      1 + 2*(entries.map Prod.fst).sum + 4*(entries.map Prod.snd).sum +
      4*pairSum (entries.map Prod.fst) := by
  induction entries with
  | nil => simp [pairSum]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pairSum]
    set u := x.1
    set v := x.2
    set S := (xs.map Prod.fst).sum
    set T := (xs.map Prod.snd).sum
    set E := pairSum (xs.map Prod.fst)
    calc
      _ = 1 + 2*(u+S) + 4*(v+T) + 4*(u*S+E) +
          8*(u*(T+E) + v*S + 2*v*(T+E)) := by ring
      _ = _ := by rw [show (8 : ZMod 8) = 0 by decide]; simp

/-- A principal unit square is invisible to the first dyadic jet. -/
theorem principal_unit_square_mod_four (b : ZMod 4) : (1 + 2*b)^2 = 1 := by
  calc
    _ = 1 + 4*(b+b^2) := by ring
    _ = _ := by rw [show (4 : ZMod 4) = 0 by decide]; simp

/-- Rewriting the odd residue sign in terms of the total determinant unit. -/
theorem determinant_bit (r e o : ZMod 2) :
    r*e + (r-1)*o = e + (r-1)*(e+o) := by ring

/-- The leading coefficient in the regular-complement resultant occurs once. -/
theorem resultant_exponent (n t : ℤ) :
    (n-1-t) - t + 2 - (n-2*t) = 1 := by ring

/-- The skew sign from a tame even-contact block cancels its Hasse sign. -/
theorem even_contact_exponent (k : ℤ) :
    k*(2*k-1)+k = 2*k^2 := by ring

/-- Valuation in the two Jordan blocks of a ramified trace pairing. -/
theorem ramified_jordan_valuation (e q r : ℕ) (h : r ≤ e) :
    q*(e-r)+(q+1)*r = q*e+r := by
  calc
    _ = q*((e-r)+r)+r := by ring
    _ = _ := by rw [Nat.sub_add_cancel h]

theorem large_tame_anchor_characters :
    Nat.powMod 337 51149 102299 = 1 ∧
    Nat.powMod (337*74651) 51149 102299 = 102298 ∧
    Nat.powMod 56322 51149 102299 = 1 := by decide +kernel

end Yamamura.Research.SplitProbeObstruction
