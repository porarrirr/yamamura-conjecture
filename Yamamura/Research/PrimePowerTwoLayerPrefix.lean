module

public import Yamamura.Research.PrimePowerModularResultant
public import Yamamura.Research.PAdicBandReduction
import all Yamamura.Research.PAdicBandReduction
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.PrimePowerTwoLayerPrefix

open Polynomial Finset PrimePowerModularResultant
open PAdicBandReduction

variable {p : ℕ} [Fact p.Prime]

/-- Denominator inversion in the two-digit ring. The active index lies below
`p²`; a multiple of `p` uses its quotient rather than the nonunit itself. -/
def coefficient (p k : ℕ) : ZMod (p^2) :=
  if k%p=0 then ((k/p : ℕ) : ZMod (p^2))⁻¹ else (p : ZMod (p^2))*(k : ZMod (p^2))⁻¹

private theorem primeP : p.Prime := Fact.out

private theorem coeff_off (e n k : ℕ) (he : 1≤e) (hlo : p^e≤n)
    (hk : 1≤k) (hkn : k≤n) (hne : ¬ p^(e-1)∣k) :
    (p^2)∣lcmRange n/k := by
  have hL0 : lcmRange n≠0 := (lcmRange_pos n).ne'
  have hk0 : k≠0 := by omega
  have hkd := dvd_lcmRange hk hkn
  have hmul := Nat.div_mul_cancel hkd
  have hd0 : lcmRange n/k≠0 := by intro hz; rw [hz,zero_mul] at hmul; exact hL0 hmul.symm
  have hL := (primeP.pow_dvd_iff_le_factorization hL0).1
    (prime_pow_dvd_lcmRange primeP hlo)
  have hK : k.factorization p<e-1 := by
    by_contra! h
    exact hne ((primeP.pow_dvd_iff_le_factorization hk0).2 h)
  have hf : (lcmRange n).factorization p =
      (lcmRange n/k).factorization p+k.factorization p := by
    nth_rw 1 [← hmul]
    rw [Nat.factorization_mul hd0 hk0,Finsupp.add_apply]
  exact (primeP.pow_dvd_iff_le_factorization hd0).2 (by omega : 2≤_)

private theorem inv_check_ring (d : ℕ) (hne : d%p≠0) :
    (d : ZMod (p^2)) * (d : ZMod (p^2))⁻¹=1 := by
  apply ZMod.mul_inv_of_unit
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow (primeP (p:=p)) (by decide)).2
    (fun h => hne (Nat.dvd_iff_mod_eq_zero.1 h))

private theorem coeff_active (Q L u k : ℕ) (hq : 0<Q)
    (hL : L=u*p*Q) (hkd : k*Q∣L) (hk : 0<k) (hki : k<p^2) :
    ((L/(k*Q) : ℕ) : ZMod (p^2)) = (u : ZMod (p^2))*coefficient p k := by
  have hmul : L/(k*Q)*k=u*p := by
    apply Nat.eq_of_mul_eq_mul_right hq
    rw [Nat.mul_assoc,Nat.div_mul_cancel hkd,← hL]
  have hcast := congrArg (fun x : ℕ => (x : ZMod (p^2))) hmul
  rw [Nat.cast_mul,Nat.cast_mul] at hcast
  unfold coefficient
  by_cases hz : k%p=0
  · rw [ite_eq_left hz]
    have hkd1 : (k/p)*p=k := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hz)
    have hmul' : L/(k*Q)*(k/p)=u := by
      apply Nat.eq_of_mul_eq_mul_right (primeP (p:=p)).pos
      rwa [Nat.mul_assoc,hkd1]
    have hcast' := congrArg (fun x : ℕ => (x : ZMod (p^2))) hmul'
    rw [Nat.cast_mul] at hcast'
    have hq_lt : k/p<p :=
      (Nat.div_lt_iff_lt_mul (primeP (p:=p)).pos).2 (by simpa [pow_two] using hki)
    have hq_pos : 0<k/p := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h,zero_mul] at hkd1
      omega
    have hu := inv_check_ring (p:=p) (k/p) (by rw [Nat.mod_eq_of_lt hq_lt]; exact hq_pos.ne')
    rw [← hcast',mul_assoc,hu,mul_one]
  · rw [ite_eq_right hz,← mul_assoc,← hcast,mul_assoc,inv_check_ring k hz,mul_one]

/-- Actual two-layer polynomial modulo an arbitrary prime square. -/
theorem cleared_prefix_poly (e n : ℕ) (he : 1≤e)
    (hlo : p^e≤n) (hhi : n<p^(e+1)) :
    let Q := p^(e-1)
    (clearedTruncatedLog n).map (Int.castRingHom (ZMod (p^2))) =
      C ((lcmRange n/p^e : ℕ) : ZMod (p^2)) *
        (C ((if decide (e=1) then (p:ℕ) else 0):ZMod (p^2)) +
          ∑ j ∈ range (n/Q), C (coefficient p (j+1)) * X^((j+1)*Q)) := by
  dsimp only
  let Q := p^(e-1)
  let u := lcmRange n/p^e
  have hQ : 0<Q := pow_pos (primeP (p:=p)).pos _
  have heQ : p^e=p*Q := by dsimp [Q]; rw [← pow_succ',Nat.sub_add_cancel he]
  have hLo : p^e≤n := by omega
  have hL : lcmRange n=u*p*Q := by
    rw [mul_assoc,← heQ]
    exact (Nat.div_mul_cancel (prime_pow_dvd_lcmRange primeP hLo)).symm
  have hHiM : n/Q<p^2 := (Nat.div_lt_iff_lt_mul hQ).2 (by
    rwa [pow_succ',heQ,← mul_assoc,← pow_two] at hhi)
  change _ = C (u : ZMod (p^2)) *
    (C ((if decide (e=1) then (p:ℕ) else 0):ZMod (p^2)) +
       ∑ j ∈ range (n/Q), C (coefficient p (j+1)) * X^((j+1)*Q))
  rw [mul_add,Finset.mul_sum,← C_mul]
  unfold clearedTruncatedLog
  simp only [Polynomial.map_add,Polynomial.map_sum,Polynomial.map_C,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Int.coe_castRingHom,Int.cast_natCast]
  have hconst : (lcmRange n : ZMod (p^2)) =
      (u : ZMod (p^2))*((if decide (e=1) then (p:ℕ) else 0):ZMod (p^2)) := by
    rw [hL,Nat.cast_mul,Nat.cast_mul]
    by_cases h : e=1
    · subst e
      simp [Q]
    · have hzero : ((p : ℕ) : ZMod (p^2))*(Q : ZMod (p^2))=0 := by
        rw [← Nat.cast_mul,← heQ,ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow p (by omega : 2≤e)
      rw [mul_assoc,hzero]
      simp [h]
  rw [hconst]
  congr 1
  have hfilter :
      ∑ k ∈ range n, C (↑(lcmRange n/(k+1)) : ZMod (p^2))*(X:(ZMod (p^2))[X])^(k+1) =
        ∑ k ∈ (range n).filter (fun k => Q∣k+1),
          C (↑(lcmRange n/(k+1)) : ZMod (p^2))*(X:(ZMod (p^2))[X])^(k+1) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    split_ifs with hd
    · rfl
    · have hz : (↑(lcmRange n/(k+1)) : ZMod (p^2))=0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (coeff_off e n (k+1) he hLo (by omega) (by omega) hd)
      rw [hz,C_0,zero_mul]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun j _ => (j+1)*Q-1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := mem_range.mp hj
    have hle : (j+1)*Q≤n := (Nat.le_div_iff_mul_le hQ).1 hj'
    have hp : 1≤(j+1)*Q := Nat.mul_pos (by omega) hQ
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hp]
    exact dvd_mul_left Q (j+1)
  · intro j1 _ j2 _ heq
    have h1 : 1≤(j1+1)*Q := Nat.mul_pos (by omega) hQ
    have h2 : 1≤(j2+1)*Q := Nat.mul_pos (by omega) hQ
    have hm : (j1+1)*Q=(j2+1)*Q := by omega
    have hh := Nat.eq_of_mul_eq_mul_right hQ hm
    omega
  · intro k hk
    obtain ⟨hk',⟨c,hc⟩⟩ := mem_filter.mp hk
    have hk'' := mem_range.mp hk'
    have hcp : 0<c := Nat.pos_of_ne_zero (fun hz => by
      rw [hz,mul_zero] at hc
      omega)
    have hcl : c≤n/Q := (Nat.le_div_iff_mul_le hQ).2 (by rw [mul_comm,← hc]; omega)
    refine ⟨c-1,mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hcp,mul_comm,← hc]
    omega
  · intro j hj
    have hj' := mem_range.mp hj
    have hle : (j+1)*Q≤n := (Nat.le_div_iff_mul_le hQ).1 hj'
    have hp : 1≤(j+1)*Q := Nat.mul_pos (by omega) hQ
    rw [Nat.sub_add_cancel hp,coeff_active Q _ u (j+1) hQ hL (dvd_lcmRange hp hle)
      (by omega) (by omega),C_mul]
    ring


end Yamamura.Research.PrimePowerTwoLayerPrefix
