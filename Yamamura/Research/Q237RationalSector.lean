import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Order.Ring.Nat

namespace Yamamura.Research.Q237RationalSector

/-- Low packet parity survives all higher packets of even residue degree. -/
theorem sector_survival (a b : ℕ) (ha : a % 2 = 1) (hb : b % 2 = 0) :
    (a+b) % 2 = 1 := by
  omega

theorem evenResidueDegree (f v : ℕ) (hf : f % 2 = 0) :
    (f*v) % 2 = 0 := by
  rw [Nat.mul_mod, hf, zero_mul]
  decide

/-- The masks of the eight verified residue-character rows. -/
def masks : List Nat := [53,36,10,18,167,160,30,226]

def dot (r x : Nat) : Bool :=
  ((List.range 8).foldl
    (fun z j => z + (if r.testBit j && x.testBit j then 1 else 0)) 0) % 2 == 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- No nonzero vector of packet choices has trivial character at every row. -/
theorem separates_nonzero :
    ∀ x : Fin 256, x.val ≠ 0 → masks.any (fun r => dot r x.val) = true := by
  decide

theorem full_product_at_17 : dot 167 255 = true := by decide

end Yamamura.Research.Q237RationalSector
