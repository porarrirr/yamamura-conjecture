module

set_option maxRecDepth 10000

namespace Yamamura.Research.HighestBandDeflatedTrace

public section

/-- Linear modular powering is sufficient here because all displayed exponents
in the first-digit certificate are at most `59`. -/
def modPowLinear (x k m : Nat) : Nat :=
  match k with
  | 0 => 1 % m
  | k + 1 => (modPowLinear x k m * x) % m

/-- Inverses of `1,...,58` modulo `59²`, with a dummy zeroth entry. -/
def inverse59sq : List Nat := [0,1,1741,2321,2611,2785,2901,1492,3046,1934,3133,633,3191,2410,746,3249,1523,2662,967,2565,3307,2818,2057,3027,3336,557,1205,1805,373,3361,3365,2695,2502,211,1331,2387,2224,1129,3023,3124,3394,2632,1409,1781,2769,1083,3254,2296,1668,1705,2019,3208,2343,1642,2643,1519,1927,855,3421]

/-- Kernel-reduced check that every table entry is the claimed inverse. -/
theorem inverse59sq_check :
    (List.range' 1 58).map (fun j => j * inverse59sq.getD j 0 % 3481) =
      List.replicate 58 1 := by
  rfl

/-- The harmonic numerator used in the modulo-`59²` first-digit calculation. -/
def harmonicPart59 (r : Nat) : Nat :=
  let pp := 3481
  let tt := modPowLinear r 59 pp
  (List.range' 1 58).foldl
    (fun acc j => (acc + modPowLinear tt j pp * inverse59sq.getD j 0) % pp) 0

/-- The incomplete-block contribution modulo `59`. -/
def tailPart59 (b r : Nat) : Nat :=
  let pp := 3481
  let tt := modPowLinear r 59 pp
  (List.range' 1 58).foldl
    (fun acc j => if j ≤ b then
        (acc + modPowLinear tt j pp * inverse59sq.getD j 0) % 59
      else acc) 0

/-- The exact blocked first digit from the paper certificate. -/
def digit59 (e b r : Nat) : Nat :=
  (harmonicPart59 r / 59 + tailPart59 b r + (if e = 1 then 1 else 0)) % 59

/-- The eight nonidentity roots in the highest 59-adic band have the displayed digits. -/
theorem highest_band_split_digits :
    [digit59 4 6 4, digit59 4 6 5, digit59 4 6 12, digit59 4 6 15,
     digit59 4 6 16, digit59 4 6 21, digit59 4 6 45, digit59 4 6 48] =
    [3, 36, 52, 43, 46, 54, 44, 40] := by
  rfl

theorem highest_band_split_singularity :
    [harmonicPart59 4 % 59, harmonicPart59 5 % 59, harmonicPart59 12 % 59,
     harmonicPart59 15 % 59, harmonicPart59 16 % 59, harmonicPart59 21 % 59,
     harmonicPart59 45 % 59, harmonicPart59 48 % 59] =
    [0, 0, 0, 0, 0, 0, 0, 0] := by
  rfl

/-- The identity fibre has first digit `29`. -/
theorem highest_band_identity_digit : digit59 4 6 1 = 29 := by
  rfl

/-- The normalized unit product is congruent to `10` modulo `59`. -/
theorem highest_band_unit_product :
    ((60 - 4) * 3 * ((60 - 5) * 36) * ((60 - 12) * 52) * ((60 - 15) * 43) *
      ((60 - 16) * 46) * ((60 - 21) * 54) * ((60 - 45) * 44) * ((60 - 48) * 40)) % 59 = 10 := by
  rfl

/-- Exhaustive modular square scan: `10` is not a square modulo `59`. -/
theorem ten_nonsquare_mod59_scan :
    (List.range 59).any (fun x => x ^ 2 % 59 == 10) = false := by
  rfl

/-- Numerical data identifying the base of the 59-adic tower. -/
theorem tower_base_data :
    26535 ^ 2 = 704106225 ∧
    704106225 / 59 ^ 3 = (59 - 1) * 59 + 6 := by
  constructor <;> rfl

/-- The first hard member of the square tower, at `j = 3`. -/
theorem tower_first_hard_member :
    704106225 * 59 ^ (2 * 3) = 29699576310450015225 := by
  rfl

end

end Yamamura.Research.HighestBandDeflatedTrace
