module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite sign arithmetic for unit twists of a cubic reciprocity probe.
The Kummer and Hilbert-symbol statements are not formalized here. -/

namespace Yamamura.Research.CubicUnitTwist

public structure Triple where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq

public def Triple.rotate (v : Triple) : Triple := ⟨v.c, v.a, v.b⟩
public def Triple.add (v w : Triple) : Triple := ⟨v.a ^^ w.a, v.b ^^ w.b, v.c ^^ w.c⟩
public def Triple.even (v : Triple) : Bool := !(v.a ^^ v.b ^^ v.c)
public def Triple.constant (v : Triple) : Bool := (v.a == v.b) && (v.b == v.c)
public def Triple.dot (v w : Triple) : Bool :=
  (v.a && w.a) ^^ (v.b && w.b) ^^ (v.c && w.c)

/-- Raw conjugate residue signs are only meaningful modulo a constant
triple when paired with an even column. -/
public def columnSigns (col raw : Triple) : Triple :=
  let d := raw.add raw.rotate
  ⟨col.dot d, col.dot d.rotate, col.dot d.rotate.rotate⟩

public def goodSlots (tau signs : Triple) : Bool :=
  ((tau.a ^^ tau.b) && signs.a) ||
  ((tau.b ^^ tau.c) && signs.b) ||
  ((tau.c ^^ tau.a) && signs.c)

/-- For nonzero even dyadic and stationary triples, a ratio with nonzero
dyadic contrast marks the column iff the raw residue signs are nonconstant. -/
public theorem marks_iff (tau col raw : Triple)
    (ht : tau.even = true) (hnt : tau.constant = false)
    (hc : col.even = true) (hnc : col.constant = false) :
    goodSlots tau (columnSigns col raw) = !raw.constant := by
  rcases tau with ⟨a,b,c⟩
  rcases col with ⟨d,e,f⟩
  rcases raw with ⟨g,h,i⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> cases h <;> cases i <;>
    simp_all [Triple.even, Triple.constant, Triple.add, Triple.rotate, Triple.dot,
      columnSigns, goodSlots]

/-- Unit twisting enlarges each fixed even column's available mark set
from one plane of residue signs to the union of two independent planes. -/
public theorem twist_marks_iff (tau col raw unit : Triple)
    (ht : tau.even = true) (hnt : tau.constant = false)
    (hc : col.even = true) (hnc : col.constant = false) :
    (goodSlots tau (columnSigns col raw) ||
     goodSlots tau (columnSigns col (raw.add unit))) =
      (!raw.constant || !unit.constant) := by
  rw [marks_iff tau col raw ht hnt hc hnc,
      marks_iff tau col (raw.add unit) ht hnt hc hnc]
  rcases raw with ⟨a,b,c⟩
  rcases unit with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    decide

/-- The known fully split column has identical contributions in the two lanes,
so twisting kills its mark at all three indices. The residual after that
column is removed has distinct contributions. -/
public theorem actual_residual_arithmetic :
    (⟨true,false,true⟩ : Triple).add
        ((⟨true,false,true⟩ : Triple).add ⟨false,true,true⟩) =
      ⟨false,true,true⟩ ∧
    (⟨false,true,true⟩ : Triple).add ⟨true,true,false⟩ =
      ⟨true,false,true⟩ ∧
    (⟨false,true,true⟩ : Triple).add ⟨false,true,true⟩ =
      ⟨false,false,false⟩ := by decide

/-- Exact bit arithmetic after the three additional certified singleton
columns are removed. The zero first lane at the fully split singleton
leaves the original detector silent; the second lane is marked. -/
public theorem singleton_residual_arithmetic :
    (((⟨false,true,true⟩ : Triple).add ⟨true,false,true⟩).add
          ⟨true,false,true⟩).add ⟨false,false,false⟩ = ⟨false,true,true⟩ ∧
    (((⟨true,true,false⟩ : Triple).add ⟨false,true,true⟩).add
          ⟨true,false,true⟩).add ⟨true,false,true⟩ = ⟨true,false,true⟩ ∧
    goodSlots ⟨false,true,true⟩ ⟨false,false,false⟩ = false ∧
    goodSlots ⟨false,true,true⟩ ⟨true,false,true⟩ = true := by decide

end Yamamura.Research.CubicUnitTwist
