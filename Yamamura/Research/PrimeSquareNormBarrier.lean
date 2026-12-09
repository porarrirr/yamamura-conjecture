module
public import Yamamura.Research.BandResultantCompression
import all Yamamura.Research.BandResultantCompression
import Mathlib.Tactic
@[expose] public section
namespace Yamamura.Research.PrimeSquareNormBarrier

open Polynomial

/-- A monic odd-degree divisor of (X^n-1) has norm whose (n)-th power is one. -/
theorem monic_odd_divisor_norm {p n : ℕ} [Fact p.Prime] {H : (ZMod p)[X]}
    (hH : H.Monic) (hodd : Odd H.natDegree) (hn : 0<n)
    (hdiv : H∣X^n-1) : (-H.coeff 0)^n=1 := by
  obtain ⟨Q,hQ⟩ := hdiv
  have hQc : Q≠0 := by
    intro hz
    rw [hz,mul_zero] at hQ
    have hx := congrArg (fun F : (ZMod p)[X] => F.coeff n) hQ
    simp [coeff_X_pow,coeff_one,hn.ne'] at hx
  have hdeg : Q.natDegree+H.natDegree≤n := by
    have h := natDegree_sub_le (X^n : (ZMod p)[X]) (1 : (ZMod p)[X])
    rw [hQ,natDegree_mul hH.ne_zero hQc,natDegree_X_pow,natDegree_one,max_eq_left (Nat.zero_le _)] at h
    simpa only [Nat.add_comm] using h
  have hre : ((X^n : (ZMod p)[X])) = 1+H*Q := by
    rw [← hQ]
    ring
  have hr : H.resultant (X^n) H.natDegree n=1 := by
    rw [hre,resultant_add_mul_right _ _ _ _ _ hdeg le_rfl,← C_1,resultant_C_right,
      hH.coeff_natDegree,one_pow,one_pow,mul_one]
  rwa [resultant_X_pow_right _ _ _ le_rfl,pow_mul,hodd.neg_one_pow,← mul_pow,neg_one_mul] at hr

open BandResultantCompression

open Finset

/-- The whole last band contains the root 1 at every odd prime. -/
theorem last_band_eval_one {p : ℕ} [Fact p.Prime] (hp2 : 2<p) :
    (monicBand p (p-1)).eval 1=0 := by
  let S : ZMod p := ∑ i ∈ range (p-1), ((i+1:ℕ):ZMod p)⁻¹
  have hpair : S= -S := by
    dsimp only [S]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ => p-2-i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_range] at hi ⊢
      omega
    · intro i hi j hj hij
      simp only [mem_range] at hi hj
      omega
    · intro j hj
      simp only [mem_range] at hj
      refine ⟨p-2-j,mem_range.mpr (by omega),by omega⟩
    · intro i hi
      have hi0 := mem_range.mp hi
      have hsum : i+1+(p-2-i+1)=p := by omega
      have hcast : ((p-2-i+1:ℕ):ZMod p) = -((i+1:ℕ):ZMod p) := by
        apply eq_neg_of_add_eq_zero_left
        have hh := congrArg (fun a : ℕ => (a:ZMod p)) hsum
        rw [Nat.cast_add,ZMod.natCast_self] at hh
        exact (add_comm ((p-2-i+1:ℕ):ZMod p) ((i+1:ℕ):ZMod p)).trans hh
      rw [hcast,inv_neg,neg_neg]
  have hmul : (2 : ZMod p) * S=0 := by linear_combination hpair
  have ht : (2:ZMod p)≠0 := nonzero_natCast_of_lt (by decide : 0<(2:ℕ)) hp2
  have hS := (mul_eq_zero.mp hmul).resolve_left ht
  unfold monicBand
  simp only [eval_mul,eval_C,eval_finsetSum,eval_pow,eval_X,one_pow,mul_one]
  change (↑(p-1) : ZMod p)*S=0
  rw [hS,mul_zero]

/-- On every unramified square, an active whole even band
forces the square root to share a prime factor with `p-1`. -/
theorem even_band_square_shared_prime
    {p s m : ℕ} [Fact p.Prime] (hp2 : 2<p) (hs : 0<s)
    (hm : 0<m) (hmp : m<p) (hEven : Even m)
    (hsp : s%p≠0) (hdiv : monicBand p m ∣ geom (ZMod p) (s^2-1)) :
    ¬ s.Coprime (p-1) := by
  intro hc
  have hn : 1≤s^2 := Nat.succ_le_of_lt (pow_pos hs _)
  by_cases hlast : m=p-1
  · obtain ⟨Q,hQ⟩ := hdiv
    rw [hlast] at hQ
    have hh := congrArg (eval (1:ZMod p)) hQ
    rw [eval_mul,last_band_eval_one hp2,zero_mul] at hh
    have heval : (geom (ZMod p) (s^2-1)).eval 1=(s^2 : ℕ) := by
      simp [geom,Nat.sub_add_cancel hn]
    rw [heval,Nat.cast_pow] at hh
    have hv : (s:ZMod p)≠0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
      exact hsp
    exact (pow_ne_zero _ hv) hh
  · have hprod : (X : (ZMod p)[X])^(s^2)-1 =
        geom (ZMod p) (s^2-1)*(X-1) := by
      simpa only [geom,Nat.sub_add_cancel hn] using (geom_sum_mul (X:(ZMod p)[X]) (s^2)).symm
    have hroot : monicBand p m ∣ (X : (ZMod p)[X])^(s^2)-1 := by
      rw [hprod]
      exact hdiv.trans (dvd_mul_right _ _)
    obtain ⟨hmon,hdeg⟩ := monicBand_monic_degree hm hmp
    have hodd : Odd (monicBand p m).natDegree := by
      rw [hdeg]
      obtain ⟨k,hk⟩ := hEven
      exact ⟨k-1,by omega⟩
    have hnorm := monic_odd_divisor_norm hmon hodd (pow_pos hs _) hroot
    have hcoeff : (monicBand p m).coeff 0=(m:ZMod p) := by
      rw [monicBand_coeff]
      simp [hm]
    rw [hcoeff] at hnorm
    have hn0 : (-(m:ZMod p))≠0 := neg_ne_zero.mpr (nonzero_natCast_of_lt hm hmp)
    have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hnorm) (ZMod.orderOf_dvd_card_sub_one hn0)
    rw [(hc.pow_left 2).gcd_eq_one,Nat.dvd_one] at ho
    have heq : -(m:ZMod p)=1 := orderOf_eq_one_iff.1 ho
    have hzero : ((m+1:ℕ):ZMod p)=0 := by
      rw [Nat.cast_add,Nat.cast_one,← heq,add_neg_cancel]
    have hcontr := Nat.le_of_dvd (show 0<m+1 by omega) ((ZMod.natCast_eq_zero_iff _ _).1 hzero)
    omega

/-- For unramified prime-square degrees an active whole even band
is impossible at every higher exponent, including the last band. -/
theorem even_band_prime_square_only_first_exponent
    {p q m e : ℕ} [Fact p.Prime] (hq : q.Prime) (hm : 0<m)
    (hmp : m<p) (hEven : Even m) (he : 1≤e) (hlo : p^e≤q^2)
    (hqp : q%p≠0) (hdiv : monicBand p m ∣ geom (ZMod p) (q^2-1)) : e=1 := by
  have hp : p.Prime := Fact.out
  by_contra! hne
  have hpp : p*p≤q*q := by
    simpa only [pow_two] using (Nat.pow_le_pow_right hp.pos (show 2≤e by omega)).trans hlo
  have hpq : p≤q := by nlinarith
  have hp2 : 2<p := by obtain ⟨k,hk⟩ := hEven; omega
  apply even_band_square_shared_prime hp2 hq.pos hm hmp hEven hqp hdiv
  apply hq.coprime_iff_not_dvd.2
  intro h
  have := Nat.le_of_dvd (show 0<p-1 by omega) h
  omega

end Yamamura.Research.PrimeSquareNormBarrier
