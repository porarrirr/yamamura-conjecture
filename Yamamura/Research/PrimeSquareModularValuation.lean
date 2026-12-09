module
public import Yamamura.Research.PrimeSquareModularResultant

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.PrimeSquareModularValuation
open PrimeSquareModularResultant

open Polynomial

theorem exact_one_of_linear_lift {p : ℕ} [Fact p.Prime]
    (G F : ℤ[X]) (hmon : G.Monic) (a : ZMod (p^2)) (c : ℤ)
    (hc : (c : ZMod p)≠0)
    (ha : (G.map (Int.castRingHom (ZMod (p^2)))).eval a=0)
    (hzero : reduce p ((F.map (Int.castRingHom (ZMod (p^2)))).eval a)=0)
    (hne : (F.map (Int.castRingHom (ZMod (p^2)))).eval a≠0)
    (hcof :
      let G2 := G.map (Int.castRingHom (ZMod (p^2)))
      let F2 := F.map (Int.castRingHom (ZMod (p^2)))
      let Q := G2 /ₘ (X-C a)
      reduce p (Q.resultant F2 Q.natDegree F.natDegree)≠0) :
    ((c * G.resultant F G.natDegree F.natDegree).natAbs.factorization p)=1 := by
  have hp : p.Prime := Fact.out
  let : Fact (1<p^2) := ⟨one_lt_pow₀ hp.one_lt (by decide)⟩
  let R := ZMod (p^2)
  let f := Int.castRingHom R
  let G2 := G.map f
  let F2 := F.map f
  let Q := G2 /ₘ (X-C a)
  have hfact : G2=(X-C a)*Q := by
    have h := modByMonic_add_div G2 (X-C a)
    rw [modByMonic_X_sub_C_eq_C_eval,ha,C_0,zero_add] at h
    exact h.symm
  have hA : (X-C a).Monic := monic_X_sub_C a
  have hG2 : G2.Monic := hmon.map f
  have hQ : Q.Monic := hA.of_mul_monic_left (hfact ▸ hG2)
  have hdG : G2.natDegree=G.natDegree := hmon.natDegree_map f
  have hdim : G.natDegree=1+Q.natDegree := by
    rw [← hdG,hfact, natDegree_mul' (by rw [hA.leadingCoeff,hQ.leadingCoeff,one_mul]; exact one_ne_zero),
      natDegree_X_sub_C]
  have hdF : F2.natDegree≤F.natDegree := natDegree_map_le
  have hprod := resultant_mul_left (X-C a) Q F2 F.natDegree hdF
  rw [natDegree_X_sub_C, ← hdim, ← hfact, resultant_X_sub_C_left _ _ _ hdF] at hprod
  have hR : f (G.resultant F G.natDegree F.natDegree) =
      F2.eval a * Q.resultant F2 Q.natDegree F.natDegree := by
    rw [← resultant_map_map]
    exact hprod
  let A : ℤ := c * G.resultant F G.natDegree F.natDegree
  have hAeq : f A=f c*(F2.eval a*Q.resultant F2 Q.natDegree F.natDegree) := by
    change f (c*G.resultant F G.natDegree F.natDegree)=_
    rw [map_mul,hR]
  have hc' : reduce p (f c)≠0 := by simpa [f] using hc
  have hb : IsUnit (Q.resultant F2 Q.natDegree F.natDegree) :=
    unit_of_reduce_ne_zero _ hcof
  have hnc : IsUnit (f c) := unit_of_reduce_ne_zero _ hc'
  have hz : reduce p (f A)=0 := by
    change reduce p (F2.eval a)=0 at hzero
    rw [hAeq]
    simp only [map_mul,hzero,zero_mul,mul_zero]
  have hnz : f A≠0 := by
    rw [hAeq, ← mul_assoc, mul_comm (f c) (F2.eval a), mul_assoc, mul_comm (F2.eval a)]
    exact (hnc.mul hb).mul_right_eq_zero.not.mpr hne
  have hpdiv : p∣A.natAbs := by
    have hh : (A : ZMod p)=0 := by simpa [f] using hz
    exact Int.natAbs_dvd_natAbs.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hh)
  have hnot : ¬ p^2∣A.natAbs := by
    intro hd
    apply hnz
    change (A : ZMod (p^2))=0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natAbs_dvd_natAbs.1 hd)
  have ha0 : A.natAbs≠0 := by
    intro h
    rw [Int.natAbs_eq_zero] at h
    exact hnz (by simp [h])
  have hlo := (hp.pow_dvd_iff_le_factorization ha0).1 (by simpa using hpdiv : p^1∣A.natAbs)
  have hhi : A.natAbs.factorization p<2 := by
    by_contra! h
    exact hnot ((hp.pow_dvd_iff_le_factorization ha0).2 h)
  change A.natAbs.factorization p=1
  omega


theorem exact_one_of_linear_lift_coprime {p : ℕ} [Fact p.Prime]
    (G F : ℤ[X]) (hmon : G.Monic) (a : ZMod (p^2)) (c : ℤ)
    (hc : (c : ZMod p)≠0)
    (ha : (G.map (Int.castRingHom (ZMod (p^2)))).eval a=0)
    (hzero : reduce p ((F.map (Int.castRingHom (ZMod (p^2)))).eval a)=0)
    (hne : (F.map (Int.castRingHom (ZMod (p^2)))).eval a≠0)
    (hcof :
      let G2 := G.map (Int.castRingHom (ZMod (p^2)))
      let F2 := F.map (Int.castRingHom (ZMod (p^2)))
      let Q := G2 /ₘ (X-C a)
      IsCoprime (Q.map (reduce p)) (F2.map (reduce p))) :
    ((c * G.resultant F G.natDegree F.natDegree).natAbs.factorization p)=1 := by
  apply exact_one_of_linear_lift G F hmon a c hc ha hzero hne
  let f := Int.castRingHom (ZMod (p^2))
  let G2 := G.map f
  let F2 := F.map f
  let Q := G2 /ₘ (X-C a)
  let f1 := reduce p
  let Q1 := Q.map f1
  let F1 := F2.map f1
  change IsCoprime Q1 F1 at hcof
  change f1 (Q.resultant F2 Q.natDegree F.natDegree)≠0
  have hfact : G2=(X-C a)*Q := by
    have h := modByMonic_add_div G2 (X-C a)
    rw [modByMonic_X_sub_C_eq_C_eval,ha,C_0,zero_add] at h
    exact h.symm
  have hG2 : G2.Monic := hmon.map f
  have hQ : Q.Monic := (monic_X_sub_C a).of_mul_monic_left (hfact ▸ hG2)
  have hQ1 := hQ.map f1
  have hdQ : Q1.natDegree=Q.natDegree := hQ.natDegree_map f1
  have hdF : F1.natDegree≤F.natDegree := natDegree_map_le.trans natDegree_map_le
  have hpad : Q1.resultant F1 Q1.natDegree F.natDegree = resultant Q1 F1 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hdF
    rw [hk, resultant_add_right_deg _ _ _ _ _ le_rfl, hQ1.coeff_natDegree,one_pow,one_mul]
  rw [← resultant_map_map]
  change Q1.resultant F1 Q.natDegree F.natDegree≠0
  rw [← hdQ,hpad]
  exact resultant_ne_zero _ _ hcof

end Yamamura.Research.PrimeSquareModularValuation
