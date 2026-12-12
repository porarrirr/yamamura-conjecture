module

public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Yamamura.Research.QuadraticInertContentRatio
 
set_option exponentiation.threshold 2048

/-- The half-valuation of an inert packet detects exactly the parity
of the number of odd-depth Frobenius orbits. -/
theorem halfVal_parity (f : List (ℕ × ℕ)) :
    (f.map (fun x => (2 * x.1 + 1) * x.2)).sum % 2 =
      (f.map Prod.snd).sum % 2 := by
  induction f with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : (2 * a.1 + 1) % 2 = 1 := by omega
    have h2 : ((2 * a.1 + 1) * a.2) % 2 = a.2 % 2 := by
      rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod]
    rw [Nat.add_mod ((2 * a.1 + 1) * a.2), Nat.add_mod a.2, h2, ih]

/-- Multiplication in (ℤ/289)[z]/(z²+157 z+1) on least residues. -/
def mul289 (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + 288 * x.2 * y.2) % 289,
   (x.1 * y.2 + x.2 * y.1 + 132 * x.2 * y.2) % 289)

def add289 (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 + y.1) % 289, (x.2 + y.2) % 289)

def invZ : ℕ × ℕ := (132, 288)

/-- The coefficient of z^{j/17} after reindexing in the inverse
order-nine coordinate. The unit inverses use Euler exponents. -/
def coeff289 (j : ℕ) : ℕ :=
  if j % 17 = 0 then (j / 17) ^ 271 % 289
  else 17 * (j ^ 15 % 17)

def step (st : (ℕ × ℕ) × (ℕ × ℕ)) (i : ℕ) :
    (ℕ × ℕ) × (ℕ × ℕ) :=
  let v := mul289 st.1 invZ
  (v, add289 st.2 (mul289 (coeff289 (i + 1), 0) v))

def dividedForBand (b : ℕ) : ℕ × ℕ :=
  let u := ((List.range b).foldl step ((1, 0), (0, 0))).2
  (u.1 / 17, u.2 / 17)

def isDivisibleAtBand (b : ℕ) : Bool :=
  let u := ((List.range b).foldl step ((1, 0), (0, 0))).2
  u.1 % 17 == 0 && u.2 % 17 == 0

/-- The residue norm of a+bz, with z²+4z+1=0. -/
def norm17 (x : ℕ × ℕ) : ℕ :=
  (x.1 ^ 2 + 13 * x.1 * x.2 + x.2 ^ 2) % 17

set_option maxRecDepth 40000 in
set_option maxHeartbeats 9000000 in
theorem bandSeventeenContactNormTable :
    ((List.range 17).map (fun k => isDivisibleAtBand (119 + k))) =
      List.replicate 17 true ∧
    ((List.range 17).map (fun k => norm17 (dividedForBand (119 + k)))) =
      [10, 10, 8, 15, 13, 12, 15, 10, 14, 9, 15, 3, 5, 7, 4, 16, 9] := by
  decide

theorem anchor_coordinates :
    6 * 2 ^ 1020 < 4 * 9 ^ 322 ∧
    4 * 9 ^ 322 < 7 * 2 ^ 1020 ∧
    130 * 17 ^ 248 < 9 ^ 322 ∧
    9 ^ 322 < 131 * 17 ^ 248 ∧
    3 * 7 ^ 363 < 9 ^ 322 ∧
    9 ^ 322 < 4 * 7 ^ 363 ∧
    (9 : ℕ) ^ 322 % 4896 = 81 ∧
    (9 : ℕ) ^ 322 % 336 = 177 := by
  norm_num

end Yamamura.Research.QuadraticInertContentRatio
