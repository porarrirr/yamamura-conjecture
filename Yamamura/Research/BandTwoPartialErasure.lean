module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Basic

public section

namespace Yamamura.Research.BandTwoPartialErasure

/-- An erased sign imposes no Boolean bit. -/
def fits (o : Option Bool) (b : Bool) : Bool :=
  (o.map (fun a => a == b)).getD true

/-- The product sign is known only when both factors are units. -/
def productSign (a b : Option Bool) : Option Bool :=
  a.bind (fun x => b.map (fun y => Bool.xor x y))

theorem localProductCompatibility :
    ∀ (a b : Option Bool) (j : Bool),
      (∃ x y : Bool, fits a x = true ∧ fits b y = true ∧ Bool.xor x y = j) ↔
        fits (productSign a b) j = true := by decide

theorem localFirstCompatibility :
    ∀ (a b : Option Bool) (i : Bool),
      (∃ x y : Bool, fits a x = true ∧ fits b y = true ∧ x = i) ↔
        fits a i = true := by decide

theorem localSecondCompatibility :
    ∀ (a b : Option Bool) (i : Bool),
      (∃ x y : Bool, fits a x = true ∧ fits b y = true ∧ y = i) ↔
        fits b i = true := by decide

/-- The nuisance support is 3, 5, 7. Its sign rows at the five probes for s=83. -/
def equations83 (a b c : Bool) : List Bool :=
  [Bool.xor a b, Bool.xor a c, Bool.xor a c, Bool.xor a b, Bool.xor a b]

/-- And at the five probes for s=165. -/
def equations165 (a b c : Bool) : List Bool :=
  [Bool.xor b c, Bool.xor a c, Bool.xor b c, a, a]

theorem root83_erase_second_is_compatible :
    ∃ a b c : Bool, (equations83 a b c).take 4 = [true, true, true, true] := by decide

theorem root83_keep_second_is_incompatible :
    ¬ ∃ a b c : Bool, equations83 a b c = [true, true, true, true, false] := by decide

theorem root165_erase_first_is_compatible :
    ∃ a b c : Bool, (equations165 a b c).take 4 = [false, true, false, true] := by decide

theorem root165_keep_first_is_incompatible :
    ¬ ∃ a b c : Bool, equations165 a b c = [false, true, false, true, false] := by decide

end Yamamura.Research.BandTwoPartialErasure
