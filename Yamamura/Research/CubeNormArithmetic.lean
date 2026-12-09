module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Yamamura.Research.BandResultantCompression
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.CubeNormArithmetic

open Polynomial

noncomputable def cubePoly (R : Type*) [CommRing R] : R[X] := X^2+X+1

def cubeNorm (a b : ℤ) : ℤ := a^2-a*b+b^2

theorem cube_degree_monic (R : Type*) [CommRing R] [Nontrivial R] :
    (cubePoly R).natDegree=2 ∧ (cubePoly R).Monic := by
  have h1 : ((X+1 : R[X])).natDegree=1 := natDegree_X_add_C _
  have hd : (cubePoly R).natDegree=2 := by
    unfold cubePoly
    rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt,
      natDegree_X_pow]
    simp [h1]
  have hc : (cubePoly R).coeff 2=1 := by simp [cubePoly,coeff_one,coeff_X,coeff_X_pow]
  exact ⟨hd,by rwa [Monic,leadingCoeff,hd]⟩

theorem resultant_cube_linear (a b : ℤ) :
    (cubePoly ℤ).resultant (C a+C b*X) 2 1 = cubeNorm a b := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![a,0,1; b,a,1; 0,b,1]
  have h : sylvester (cubePoly ℤ) (C a+C b*X) 2 1 = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,sylvester,Fin.addCases,cubePoly,coeff_add,coeff_one,coeff_X,
        coeff_X_pow,coeff_C_mul,coeff_C,Matrix.of_apply] <;> rw [← C_eq_intCast, coeff_C] <;> simp
  rw [resultant,h,Matrix.det_fin_three]
  simp [A,cubeNorm]
  ring

theorem resultant_cube_as_norm_with_rem (P : ℤ[X]) (hP : 2≤P.natDegree) :
    ∃ a b : ℤ, P %ₘ cubePoly ℤ = C a+C b*X ∧
      (cubePoly ℤ).resultant P 2 P.natDegree=cubeNorm a b := by
  obtain ⟨hd,hm⟩ := cube_degree_monic ℤ
  let r := P %ₘ cubePoly ℤ
  have hred := BandResultantCompression.resultant_modByMonic_small (cubePoly ℤ) P hm
    (hd ▸ hP)
  rw [hd] at hred
  have h1 : r.natDegree≤1 := by
    have hn : cubePoly ℤ≠1 := by intro h; rw [h,natDegree_one] at hd; omega
    have hh := natDegree_modByMonic_lt P hm hn
    rw [hd] at hh
    exact Nat.le_of_lt_succ hh
  obtain ⟨b,a,hr⟩ := exists_eq_X_add_C_of_natDegree_le_one h1
  have hR : (cubePoly ℤ).resultant r 2 2=(cubePoly ℤ).resultant r 2 1 := by
    have hp := resultant_add_right_deg (cubePoly ℤ) r 2 1 1 h1
    have hc : (cubePoly ℤ).coeff 2=1 := by rw [← hd]; exact hm.coeff_natDegree
    rw [hc,one_pow,one_mul] at hp
    exact hp
  refine ⟨a,b,by simpa [r,add_comm] using hr,?_⟩
  rw [hred,hR,hr,add_comm,resultant_cube_linear]

theorem resultant_cube_as_norm (P : ℤ[X]) (hP : 2≤P.natDegree) :
    ∃ a b : ℤ, (cubePoly ℤ).resultant P 2 P.natDegree=cubeNorm a b := by
  obtain ⟨a,b,_,h⟩ := resultant_cube_as_norm_with_rem P hP
  exact ⟨a,b,h⟩

private local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem cube_zero_mod11 :
    ∀ a b : ZMod 11, a^2-a*b+b^2=0 → a=0 ∧ b=0 := by decide +kernel

theorem even_eleven_factorization_norm (a b : ℤ) (hn : cubeNorm a b≠0) :
    Even ((cubeNorm a b).natAbs.factorization 11) := by
  have H (t : ℕ) : ∀ x y : ℤ, x.natAbs+y.natAbs=t →
      cubeNorm x y≠0 → Even ((cubeNorm x y).natAbs.factorization 11) := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro x y ht hne
      by_cases h : (11:ℤ)∣cubeNorm x y
      · have h0 : ((cubeNorm x y : ℤ) : ZMod 11)=0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
        simp only [cubeNorm,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow] at h0
        obtain ⟨hx,hy⟩ := cube_zero_mod11 (x : ZMod 11) (y : ZMod 11) h0
        obtain ⟨x1,hx1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hx
        obtain ⟨y1,hy1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hy
        have hr : cubeNorm x y=11^2 * cubeNorm x1 y1 := by
          rw [hx1,hy1]
          unfold cubeNorm
          ring
        have hrne : cubeNorm x1 y1≠0 := by intro h; rw [hr,h,mul_zero] at hne; exact hne rfl
        have hp : 0<x1.natAbs+y1.natAbs := by
          by_contra! hz
          have hxa : x1.natAbs=0 := by omega
          have hya : y1.natAbs=0 := by omega
          rw [Int.natAbs_eq_zero] at hxa hya
          simp [hxa,hya,cubeNorm] at hrne
        have hlt : x1.natAbs+y1.natAbs<t := by
          rw [← ht,hx1,hy1,Int.natAbs_mul,Int.natAbs_mul]
          change _ < 11*x1.natAbs+11*y1.natAbs
          omega
        have h1 := ih _ hlt x1 y1 rfl hrne
        rw [hr,Int.natAbs_mul,Int.natAbs_pow,Nat.factorization_mul (by decide)
          (by simpa using hrne), Finsupp.add_apply]
        change Even ((11^2:ℕ).factorization 11+(cubeNorm x1 y1).natAbs.factorization 11)
        rw [Nat.factorization_pow_self (by decide : Nat.Prime 11)]
        exact (by decide : Even (2:ℕ)).add h1
      · have hd : ¬ 11∣(cubeNorm x y).natAbs := by
          exact fun hz => h (Int.natAbs_dvd_natAbs.1 hz)
        rw [Nat.factorization_eq_zero_of_not_dvd hd]
        decide
  exact H _ a b rfl hn

end Yamamura.Research.CubeNormArithmetic
