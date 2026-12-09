module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public noncomputable section

open Polynomial Finset

namespace Yamamura.Research.P37SplitSeed

section Generic

variable {p : ℕ} [Fact p.Prime]

theorem red_zero_iff_dvd (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem redPow_zero_iff_dvd (m : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow m x = 0 ↔ ((p : ℤ_[p])^m) ∣ x := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]

theorem isUnit_of_red_ne_zero {x : ℤ_[p]} (hx : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra hu
  exact hx ((red_zero_iff_dvd x).2 ((PadicInt.norm_lt_one_iff_dvd x).1
    (PadicInt.not_isUnit_iff.1 hu)))

/-- Lift a root of unity modulo p^m without losing precision. -/
theorem lift_unit_root (n m : ℕ) (hm : 0 < m) (hn : ¬p ∣ n) (a : ℤ_[p])
    (ha : PadicInt.toZMod a ≠ 0) (hpow : PadicInt.toZModPow m (a^n) = 1) :
    ∃ w : ℤ_[p], w^n = 1 ∧ PadicInt.toZModPow m w = PadicInt.toZModPow m a := by
  let F : ℤ_[p][X] := X^n-1
  have hd : ((p : ℤ_[p])^m) ∣ a^n-1 := by
    apply (redPow_zero_iff_dvd m _).1
    rw [map_sub,map_one,hpow,sub_self]
  have hlt : ‖a^n-1‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd _).2 ((dvd_pow_self _ (by omega : m ≠ 0)).trans hd)
  have hnz : PadicInt.toZMod (n : ℤ_[p]) ≠ 0 := by
    rw [map_natCast,ne_eq,CharP.cast_eq_zero_iff (ZMod p) p]
    exact hn
  have hderiv : ‖(n : ℤ_[p])*a^(n-1)‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    apply isUnit_of_red_ne_zero
    rw [map_mul,map_pow]
    exact mul_ne_zero hnz (pow_ne_zero _ ha)
  have haeval (x : ℤ_[p]) : F.aeval x = x^n-1 := by
    simp [F]
  have heval : F.derivative.aeval a = (n : ℤ_[p])*a^(n-1) := by
    simp [F,derivative_X_pow]
  have hH : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [haeval,heval,hderiv,one_pow]
    exact hlt
  obtain ⟨w,hw,hwclose,_⟩ := hensels_lemma hH
  rw [haeval] at hw
  have hw' := sub_eq_zero.mp hw
  rw [heval,hderiv] at hwclose
  have hclose : PadicInt.toZMod w = PadicInt.toZMod a := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (red_zero_iff_dvd _).2 ((PadicInt.norm_lt_one_iff_dvd _).1 hwclose)
  let G := ∑ j ∈ range n, w^j*a^(n-1-j)
  have hG : IsUnit G := by
    apply isUnit_of_red_ne_zero
    have hsum : PadicInt.toZMod G = (n : ZMod p)*(PadicInt.toZMod a)^(n-1) := by
      unfold G
      simp only [map_sum,map_mul,map_pow,hclose]
      rw [show (∑ j ∈ range n, (PadicInt.toZMod a)^j * (PadicInt.toZMod a)^(n-1-j)) =
          ∑ _j ∈ range n, (PadicInt.toZMod a)^(n-1) by
        refine sum_congr rfl fun j hj => ?_
        rw [← pow_add,show j+(n-1-j)=n-1 by have := mem_range.mp hj; omega]]
      simp
    rw [hsum]
    exact mul_ne_zero (by simpa using hnz) (pow_ne_zero _ ha)
  have hdiff : G*(w-a) = w^n-a^n := geom_sum₂_mul w a n
  have hdiv' : ((p : ℤ_[p])^m) ∣ w-a := by
    apply hG.dvd_mul_left.mp
    rw [hdiff,hw']
    simpa only [neg_sub] using dvd_neg.mpr hd
  refine ⟨w,hw',sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  exact (redPow_zero_iff_dvd m _).2 hdiv'

end Generic

scoped instance : Fact (Nat.Prime 37) := ⟨by decide⟩

/-- Natural representatives for all nine roots of X^9−1 modulo 37². -/
@[expose] def lifts : Fin 9 → ℕ := ![1,932,1045,787,678,1015,581,1069,737]

/-- Harmonic seed values corresponding to the nine representatives. -/
@[expose] def seedValues : Fin 9 → ℕ := ![589,1005,146,11,178,879,999,687,983]

theorem finite_root_table (i : Fin 9) : (lifts i : ZMod (37^2))^9 = 1 := by
  fin_cases i <;> decide +kernel

theorem finite_root_residue (i : Fin 9) : (lifts i : ZMod 37) ≠ 0 := by
  fin_cases i <;> decide +kernel

theorem finite_harmonic_table (i : Fin 9) :
    (∑ j ∈ range 9, (lifts i : ZMod (37^2))^(j+1)*(((j+1 : ℕ) : ZMod (37^2))⁻¹)) =
      (seedValues i : ZMod (37^2)) := by
  fin_cases i <;> decide +kernel

theorem root_table_distinct : Function.Injective (fun i : Fin 9 => (lifts i : ZMod 37)) := by
  decide +kernel

theorem all_hensel_lifts (i : Fin 9) :
    ∃ w : ℤ_[37], w^9=1 ∧ PadicInt.toZModPow 2 w = (lifts i : ZMod (37^2)) := by
  obtain ⟨w,h1,h2⟩ := lift_unit_root (p := 37) 9 2 (by decide) (by decide)
    (lifts i : ℤ_[37]) (by rw [map_natCast]; exact finite_root_residue i)
    (by rw [map_pow,map_natCast]; exact finite_root_table i)
  exact ⟨w,h1,by simpa using h2⟩

theorem red_eq_of_redPow_eq {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 0 < m)
    {a b : ℤ_[p]} (h : PadicInt.toZModPow m a = PadicInt.toZModPow m b) :
    PadicInt.toZMod a = PadicInt.toZMod b := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (red_zero_iff_dvd _).2
  apply (dvd_pow_self _ (by omega : m ≠ 0)).trans
  apply (redPow_zero_iff_dvd m _).1
  rw [map_sub,h,sub_self]

def root (i : Fin 9) : ℤ_[37] := (all_hensel_lifts i).choose

theorem root_pow (i : Fin 9) : (root i)^9=1 := (all_hensel_lifts i).choose_spec.1

theorem root_redPow (i : Fin 9) : PadicInt.toZModPow 2 (root i) = (lifts i : ZMod (37^2)) :=
  (all_hensel_lifts i).choose_spec.2

theorem root_red (i : Fin 9) : PadicInt.toZMod (root i) = (lifts i : ZMod 37) := by
  rw [red_eq_of_redPow_eq (by decide : 0<2) (b := (lifts i : ℤ_[37])) (by simpa using root_redPow i),
    map_natCast]

theorem root_injective : Function.Injective root := by
  intro i j hij
  apply root_table_distinct
  change (lifts i : ZMod 37) = (lifts j : ZMod 37)
  rw [← root_red,← root_red,hij]

/-- The first digit inverse is a true unit inverse for p-unit integers. -/
theorem padic_nat_mul_inv {p : ℕ} [Fact p.Prime] {j : ℕ} (h : ¬ p ∣ j) :
    (j : ℤ_[p])*(j : ℤ_[p]).inv = 1 := by
  apply PadicInt.mul_inv
  apply PadicInt.isUnit_iff.mp
  apply isUnit_of_red_ne_zero
  rw [map_natCast,ne_eq,CharP.cast_eq_zero_iff (ZMod p) p]
  exact h

private theorem inv_redPow_37 (j : Fin 9) :
    PadicInt.toZModPow 2 ((j.val+1 : ℕ) : ℤ_[37]).inv =
      (((j.val+1 : ℕ) : ZMod (37^2))⁻¹) := by
  have hn : ¬37 ∣ j.val+1 := by
    intro hd
    have := Nat.le_of_dvd (Nat.succ_pos j.val) hd
    have := j.isLt
    omega
  have h1 := congrArg (PadicInt.toZModPow (p := 37) 2) (padic_nat_mul_inv hn)
  rw [map_mul,map_natCast,map_one] at h1
  have hc : ((j.val+1 : ℕ) : ZMod (37^2))*(((j.val+1 : ℕ) : ZMod (37^2))⁻¹)=1 := by
    fin_cases j <;> decide +kernel
  calc
    _ = (((j.val+1 : ℕ) : ZMod (37^2))⁻¹) *
        (((j.val+1 : ℕ) : ZMod (37^2))*PadicInt.toZModPow 2 ((j.val+1 : ℕ) : ℤ_[37]).inv) := by
          rw [← mul_assoc,mul_comm (((j.val+1 : ℕ) : ZMod (37^2))⁻¹),hc,one_mul]
    _ = _ := by rw [h1,mul_one]

@[expose] def harmonicSeed (w : ℤ_[37]) : ℤ_[37] :=
  ∑ j ∈ range 9, w^(j+1)*((j+1 : ℕ) : ℤ_[37]).inv

theorem harmonicSeed_redPow (i : Fin 9) :
    PadicInt.toZModPow 2 (harmonicSeed (root i)) = (seedValues i : ZMod (37^2)) := by
  rw [harmonicSeed,map_sum,← finite_harmonic_table]
  refine sum_congr rfl fun j hj => ?_
  rw [map_mul,map_pow,root_redPow,inv_redPow_37 ⟨j,mem_range.mp hj⟩]

theorem harmonicSeed_red (i : Fin 9) :
    PadicInt.toZMod (harmonicSeed (root i)) = (seedValues i : ZMod 37) := by
  rw [red_eq_of_redPow_eq (by decide : 0<2) (b := (seedValues i : ℤ_[37]))
    (by simpa using harmonicSeed_redPow i),map_natCast]

theorem exceptional_seed (i : Fin 9) : (seedValues i : ZMod 37) = 0 ↔ i = 6 := by
  fin_cases i <;> decide +kernel

theorem exceptional_seed_mod_square :
    PadicInt.toZModPow 2 (harmonicSeed (root 6)) = (37*27 : ZMod (37^2)) := by
  rw [harmonicSeed_redPow]
  decide +kernel

end Yamamura.Research.P37SplitSeed
