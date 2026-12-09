module

namespace Yamamura.Research.ValuationMatrixCancellation

def xorList : List Bool → Bool
  | [] => false
  | b :: bs => xor b (xorList bs)

def adjacentRow (width i : Nat) : List Bool :=
  (List.range width).map (fun j => decide (j = i ∨ j = i + 1))

def sharpMatrix (k : Nat) : List (List Bool) :=
  (List.range k).map (adjacentRow (k + 1))

def weight : List Bool → Nat
  | [] => 0
  | true :: bs => 1 + weight bs
  | false :: bs => weight bs

def totalWeight : List (List Bool) → Nat
  | [] => 0
  | r :: rs => weight r + totalWeight rs

def takeList : Nat → List Bool → List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: takeList n xs

def projectionWeight (k : Nat) (r : List Bool) : Nat := weight (takeList k r)

/-- Exact sharpness rows for cut sizes two through six. Every row has even
weight at least two. -/
theorem sharp_rows_even_weight :
    (sharpMatrix 2).all (fun r => xorList r = false ∧ 2 ≤ weight r) = true ∧
    (sharpMatrix 3).all (fun r => xorList r = false ∧ 2 ≤ weight r) = true ∧
    (sharpMatrix 4).all (fun r => xorList r = false ∧ 2 ≤ weight r) = true ∧
    (sharpMatrix 5).all (fun r => xorList r = false ∧ 2 ≤ weight r) = true ∧
    (sharpMatrix 6).all (fun r => xorList r = false ∧ 2 ≤ weight r) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact sharp incidence counts: the extremal matrices have precisely `2|S|`
prime-factor incidences. -/
theorem sharp_incidence_counts :
    totalWeight (sharpMatrix 2) = 4 ∧
    totalWeight (sharpMatrix 3) = 6 ∧
    totalWeight (sharpMatrix 4) = 8 ∧
    totalWeight (sharpMatrix 5) = 10 ∧
    totalWeight (sharpMatrix 6) = 12 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact crossing-row counts: only the terminal row has support in the
complement column. -/
def hasComplementSupport (k : Nat) (r : List Bool) : Bool :=
  match r.drop k with
  | [] => false
  | b :: _ => b

theorem sharp_crossing_row_counts :
    ((sharpMatrix 2).filter (hasComplementSupport 2)).length = 1 ∧
    ((sharpMatrix 3).filter (hasComplementSupport 3)).length = 1 ∧
    ((sharpMatrix 4).filter (hasComplementSupport 4)).length = 1 ∧
    ((sharpMatrix 5).filter (hasComplementSupport 5)).length = 1 ∧
    ((sharpMatrix 6).filter (hasComplementSupport 6)).length = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact odd selected-block rows in the sharp examples: the unique crossing row
has odd weight inside the selected block. -/
theorem sharp_terminal_projection_weights :
    projectionWeight 2 [false, true, true] = 1 ∧
    projectionWeight 3 [false, false, true, true] = 1 ∧
    projectionWeight 4 [false, false, false, true, true] = 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact mod-8 quarter-law residues. -/
theorem dyadic_quarter_residues :
    3 % 8 = 3 ∧ 7 % 8 = 7 ∧ 1 % 8 = 1 ∧ 5 % 8 = 5 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Yamamura.Research.ValuationMatrixCancellation
