module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.PrimeSquareModularResultant

open Polynomial

def reduce (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2≠0)) (ZMod p)

private theorem cast_val_reduce {p : ℕ} [Fact p.Prime] (x : ZMod (p^2)) :
    (x.val : ZMod p) = reduce p x := by
  rw [← map_natCast (reduce p), ZMod.natCast_zmod_val]

theorem unit_of_reduce_ne_zero {p : ℕ} [Fact p.Prime]
    (x : ZMod (p^2)) (hx : reduce p x≠0) : IsUnit x := by
  have hp : p.Prime := Fact.out
  have hd : ¬p∣x.val := by
    rw [← ZMod.natCast_eq_zero_iff, cast_val_reduce]
    exact hx
  have h := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)).2 hd
  rwa [ZMod.natCast_zmod_val] at h

/-- In characteristic p² a nonzero element of the kernel of reduction
mod p cannot be a square. -/
theorem nonsquare_of_reduce_zero {p : ℕ} [Fact p.Prime]
    (x : ZMod (p^2)) (hx : reduce p x=0) (hn : x≠0) : ¬ IsSquare x := by
  rintro ⟨u,rfl⟩
  rw [map_mul,mul_self_eq_zero] at hx
  have hd : p∣u.val := by
    rw [← ZMod.natCast_eq_zero_iff, cast_val_reduce]
    exact hx
  obtain ⟨v,hv⟩ := hd
  have he : u = ((p : ℕ) : ZMod (p^2))*(v : ZMod (p^2)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u, hv, Nat.cast_mul]
  apply hn
  rw [← pow_two, he, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- If exactly one lifted linear factor contributes one p, and the
cofactor resultant and scalar remain units, the full product cannot
be an integer square. No p-adic splitting field is required. -/
theorem nonsquare_of_linear_lift {p : ℕ} [Fact p.Prime]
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
    ¬ IsSquare (c * G.resultant F G.natDegree F.natDegree) := by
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
  intro hs
  have hsq := hs.map f
  rw [map_mul, hR] at hsq
  have hc' : reduce p (f c)≠0 := by simpa [f] using hc
  have hb : IsUnit (Q.resultant F2 Q.natDegree F.natDegree) :=
    unit_of_reduce_ne_zero _ hcof
  have hnc : IsUnit (f c) := unit_of_reduce_ne_zero _ hc'
  apply (nonsquare_of_reduce_zero _ ?_ ?_) hsq
  · change reduce p (F2.eval a)=0 at hzero
    simp only [map_mul,hzero,zero_mul,mul_zero]
  · rw [← mul_assoc, mul_comm (f c) (F2.eval a), mul_assoc]
    rw [mul_comm (F2.eval a)]
    exact (hnc.mul hb).mul_right_eq_zero.not.mpr hne


theorem nonsquare_of_linear_lift_coprime {p : ℕ} [Fact p.Prime]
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
    ¬ IsSquare (c * G.resultant F G.natDegree F.natDegree) := by
  apply nonsquare_of_linear_lift G F hmon a c hc ha hzero hne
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

end Yamamura.Research.PrimeSquareModularResultant
