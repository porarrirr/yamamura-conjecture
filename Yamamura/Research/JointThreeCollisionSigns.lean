module

public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.JointThreeCollisionSigns

def c0 : ℕ := 540587322658434874326661654235648841838114254189064819069195044840
def c59 : ℕ := 227985784010710
def representative : ℕ :=
  11119682142588319881194177366432206922787803033204093513829016402424939859052335
def modulus : ℕ :=
  12324622458253392926197726684768986827201827841895543066467346675899363349023640

theorem relevant_primes : Nat.Prime 59 ∧ Nat.Prime 131 ∧ Nat.Prime 211 ∧ Nat.Prime 179 := by
  norm_num

theorem crt_congruences :
    representative % c0 = 138092796998468805865121295 % c0 ∧
    representative % c59 = 15532131605 % c59 ∧ representative%11=1 ∧ representative%2=1 ∧
    modulus % c0=0 ∧ modulus % c59=0 ∧ modulus%11=0 := by decide +kernel

theorem normalized_units :
    (40*34:ℕ)%59=3 ∧ (94*61:ℕ)%131=101 ∧ (143*105:ℕ)%211=34 ∧
    Nat.powMod 3 29 59=1 ∧ Nat.powMod 101 65 131=1 ∧ Nat.powMod 34 105 211=1 ∧
    Nat.powMod 159 89 179=178 := by decide +kernel

theorem angular_markers :
    Nat.powMod 34 29 59=58 ∧ Nat.powMod 38 29 59=58 ∧
    Nat.powMod (-61 % 131 : ℤ).toNat 65 131=130 ∧
    Nat.powMod (-105 % 211 : ℤ).toNat 105 211=210 ∧
    Nat.powMod 63 65 131=1 ∧ Nat.powMod 4 105 211=1 := by decide +kernel

theorem three_hasse_product :
    (((-1:ℤ)*(-1)*(-1)), ((1:ℤ)*(-1)*(-1))) = (-1,1) := by decide

end Yamamura.Research.JointThreeCollisionSigns
