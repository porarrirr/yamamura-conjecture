module

public import Yamamura.Research.PAdicBandReduction
import all Yamamura.Research.PAdicBandReduction
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.RamifiedLogFiber

open Polynomial Finset
open PAdicBandReduction

/-- If a coefficient exponent is not a multiple of (p^a), clearing
denominators gives at least (t) factors of (p) when (a+t≤e+1). -/
theorem coeff_dvd_outside_fiber {p e a t n k : ℕ}
    (hp : p.Prime) (hn : p^e≤n) (hk : 1≤k) (hkn : k≤n)
    (hat : a+t≤e+1) (h : ¬ p^a∣k) :
    p^t∣lcmRange n/k := by
  have hL0 : lcmRange n≠0 := (lcmRange_pos n).ne'
  have hk0 : k≠0 := by omega
  have hkd := dvd_lcmRange hk hkn
  have hmul := Nat.div_mul_cancel hkd
  have hD0 : lcmRange n/k≠0 := by
    intro hz
    rw [hz,zero_mul] at hmul
    exact hL0 hmul.symm
  have hL := (hp.pow_dvd_iff_le_factorization hL0).1
    (prime_pow_dvd_lcmRange hp hn)
  have hK : k.factorization p<a := by
    by_contra! h'
    exact h ((hp.pow_dvd_iff_le_factorization hk0).2 h')
  have hsum : (lcmRange n).factorization p =
      (lcmRange n/k).factorization p+k.factorization p := by
    nth_rw 1 [← hmul]
    rw [Nat.factorization_mul hD0 hk0,Finsupp.add_apply]
  exact (hp.pow_dvd_iff_le_factorization hD0).2 (by omega)

/-- For any truncated order of reduction, multiplication by a
(p^a)-power root of unity leaves the evaluation unchanged. The
hypothesis (a+t≤e+1) tells exactly which digits can be compared.
The ring need not be a field or a domain. -/
theorem eval_eq_on_fiber {R : Type*} [CommRing R] {p e a t n : ℕ}
    (hp : p.Prime) (hn : p^e≤n) (hat : a+t≤e+1)
    (hchar : (p:R)^t=0) (z ξ : R) (hξ : ξ^(p^a)=1) :
    ((clearedTruncatedLog n).map (Int.castRingHom R)).eval (z*ξ)=
      ((clearedTruncatedLog n).map (Int.castRingHom R)).eval z := by
  unfold clearedTruncatedLog
  simp only [Polynomial.map_add,Polynomial.map_sum,Polynomial.map_C,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Int.coe_castRingHom,Int.cast_natCast,eval_add,
    eval_finsetSum,eval_C,eval_mul,eval_pow,eval_X]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  by_cases h : p^a∣k+1
  · obtain ⟨j,hj⟩ := h
    rw [mul_pow,show ξ^(k+1)=1 by rw [hj,pow_mul,hξ,one_pow],mul_one]
  · obtain ⟨j,hj⟩ := coeff_dvd_outside_fiber hp hn (by omega) (by omega) hat h
    rw [hj,Nat.cast_mul,Nat.cast_pow,hchar,zero_mul,zero_mul,zero_mul]

end Yamamura.Research.RamifiedLogFiber
