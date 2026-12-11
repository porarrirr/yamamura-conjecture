module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace Yamamura.Research.ActualMarkedPairChirp

theorem chirp_exponent (n h i j k : Int) (hh : 2*h=1+k*n) :
    h*i^2+h*j^2-h*(i-j)^2 = i*j+n*(k*i*j) := by
  calc
    h*i^2+h*j^2-h*(i-j)^2 = (2*h)*(i*j) := by ring
    _ = i*j+n*(k*i*j) := by rw [hh]; ring

theorem shift_depth_one {R : Type*} [CommRing R] (p d : R) :
    p*d-p=p*(d-1) := by ring

theorem block_inverse (p u r : Nat) :
    ((u*p+r : Nat) : ZMod p)⁻¹ = (r : ZMod p)⁻¹ := by
  simp

theorem full_pair_primes : Nat.Prime 121607 ∧ Nat.Prime 729643 := by
  norm_num

theorem case_full_pair_residues :
    (6*121607+1=729643) ∧ (121607%24=23) ∧ (729643%24=19) := by
  decide +kernel

theorem case_full_pair_normalized :
    (143083 : ZMod 729643)*263348=398078 ∧
    (322272 : ZMod 729643)^2=398078 ∧
    (152506 : ZMod 729643)^2=709411 := by decide +kernel

theorem case_shift_normalized :
    (398078 : ZMod 729643)*(265461-1)*(489549-1) =
      709411*265461*489549 := by decide +kernel

theorem case_other_prime_nonsquare : ∀ x : ZMod 11, x*x ≠ 8 := by
  decide +kernel

end Yamamura.Research.ActualMarkedPairChirp
