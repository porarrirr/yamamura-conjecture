module

public import Yamamura.Research.BandResultantCompression
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.PrimePowerModularResultant

open Polynomial Finset

/-- The canonical reduction of precision in the same prime power. -/
def reducePow (p a b : ℕ) (h : b≤a) : ZMod (p^a) →+* ZMod (p^b) :=
  ZMod.castHom (pow_dvd_pow p h) (ZMod (p^b))

/-- Discard all but the first digit. -/
def reducePrime (p a : ℕ) (h : 0<a) : ZMod (p^a) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p h.ne') (ZMod p)

theorem unit_of_first_digit_ne_zero {p a : ℕ} [Fact p.Prime] {ha : 0<a}
    (x : ZMod (p^a)) (hx : reducePrime p a ha x≠0) : IsUnit x := by
  have hp : p.Prime := Fact.out
  have hv : (x.val : ZMod p)=reducePrime p a ha x := by
    rw [← map_natCast (reducePrime p a ha),ZMod.natCast_zmod_val]
  have hd : ¬p∣x.val := by rwa [← ZMod.natCast_eq_zero_iff,hv]
  have hh := (ZMod.isUnit_natCast_iff_not_dvd_pow hp ha).2 hd
  rwa [ZMod.natCast_zmod_val] at hh

private theorem monic_resultant_first_digit {p a : ℕ} [Fact p.Prime] {ha : 0<a}
    {A B : (ZMod (p^a))[X]} (hA : A.Monic) (n : ℕ) (hB : B.natDegree≤n)
    (hcop : IsCoprime (A.map (reducePrime p a ha)) (B.map (reducePrime p a ha))) :
    IsUnit (A.resultant B A.natDegree n) := by
  let f := reducePrime p a ha
  have hhA := hA.map f
  have hdA := hA.natDegree_map f
  have hdB : (B.map f).natDegree≤n := natDegree_map_le.trans hB
  have hpad : (A.map f).resultant (B.map f) (A.map f).natDegree n =
      (A.map f).resultant (B.map f) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hdB
    rw [hk,resultant_add_right_deg _ _ _ _ _ le_rfl,hhA.coeff_natDegree,one_pow,one_mul]
  apply unit_of_first_digit_ne_zero (ha:=ha)
  change f _ ≠ 0
  rw [← resultant_map_map,← hdA,hpad]
  exact resultant_ne_zero _ _ hcop

private theorem factorization_of_residue {p D : ℕ} [Fact p.Prime] {z : ℤ}
    (u : ZMod (p^(D+1))) (hu : IsUnit u)
    (hz : (z : ZMod (p^(D+1)))=(↑(p^D:ℕ):ZMod (p^(D+1)))*u) :
    z.natAbs.factorization p=D := by
  have hp : p.Prime := Fact.out
  let f : ZMod (p^(D+1)) →+* ZMod (p^D) := reducePow p (D+1) D (by omega)
  have hmod : (z : ZMod (p^D))=0 := by
    have h := congrArg f hz
    rw [map_intCast,map_mul,map_natCast,ZMod.natCast_self,zero_mul] at h
    exact h
  have hd : p^D∣z.natAbs :=
    Int.natAbs_dvd_natAbs.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hmod)
  have hnz : (z : ZMod (p^(D+1)))≠0 := by
    rw [hz]
    apply hu.mul_left_eq_zero.not.mpr
    rw [ZMod.natCast_eq_zero_iff]
    intro h
    have hh := Nat.le_of_dvd (pow_pos hp.pos D) h
    rw [pow_succ] at hh
    have hl := Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos D)
    omega
  have hn : ¬p^(D+1)∣z.natAbs := fun h => hnz
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natAbs_dvd_natAbs.1 h))
  have h0 : z.natAbs≠0 := by intro h; rw [Int.natAbs_eq_zero] at h; exact hnz (by simp [h])
  have hlo := (hp.pow_dvd_iff_le_factorization h0).1 hd
  have hhi : z.natAbs.factorization p<D+1 := by
    by_contra! h
    exact hn ((hp.pow_dvd_iff_le_factorization h0).2 h)
  omega

/-- A lifted monic component of degree d contributes exactly d*r
prime factors if its normalized remainder has depth r at all of
its residue roots and the complementary resultant remains a unit. -/
theorem exact_weight_of_lift {p d r : ℕ} [Fact p.Prime]
    (G F : ℤ[X]) (hG : G.Monic)
    (H U : (ZMod (p^(d*r+1)))[X]) (hH : H.Monic)
    (hd : H.natDegree=d) (hF : d≤F.natDegree) (hU : U.natDegree≤d)
    (hdiv : (G.map (Int.castRingHom (ZMod (p^(d*r+1))))) %ₘ H=0)
    (hrem : (F.map (Int.castRingHom (ZMod (p^(d*r+1))))) %ₘ H=C ((p^r:ℕ):ZMod (p^(d*r+1)))*U)
    (hUC : IsCoprime (H.map (reducePrime p (d*r+1) (by omega))) (U.map (reducePrime p (d*r+1) (by omega))))
    (hQC : IsCoprime
      (((G.map (Int.castRingHom (ZMod (p^(d*r+1))))) /ₘ H).map (reducePrime p (d*r+1) (by omega)))
      ((F.map (Int.castRingHom (ZMod (p^(d*r+1))))).map (reducePrime p (d*r+1) (by omega)))) :
    (G.resultant F G.natDegree F.natDegree).natAbs.factorization p=d*r := by
  have hp : p.Prime := Fact.out
  let dR := d*r+1
  let R := ZMod (p^dR)
  let : Fact (1<p^dR) := ⟨one_lt_pow₀ hp.one_lt (by dsimp [dR]; omega)⟩
  let f := Int.castRingHom R
  let G₀ := G.map f
  let F₀ := F.map f
  let Q := G₀ /ₘ H
  have hfac : G₀=H*Q := by
    have h := modByMonic_add_div G₀ H
    change G₀ %ₘ H=0 at hdiv
    rw [hdiv,zero_add] at h
    exact h.symm
  have hQ : Q.Monic := hH.of_mul_monic_left (hfac ▸ hG.map f)
  have hsum : G.natDegree=H.natDegree+Q.natDegree := by
    calc
      _ = G₀.natDegree := (hG.natDegree_map f).symm
      _ = _ := by rw [hfac,natDegree_mul' (by rw [hH.leadingCoeff,hQ.leadingCoeff,one_mul]; exact one_ne_zero)]
  have hQ_unit : IsUnit (Q.resultant F₀ Q.natDegree F.natDegree) :=
    monic_resultant_first_digit hQ F.natDegree natDegree_map_le hQC
  have hU_unit : IsUnit (H.resultant U H.natDegree H.natDegree) :=
    monic_resultant_first_digit hH H.natDegree (by rwa [hd]) hUC
  have hdeg : F₀.natDegree≤F.natDegree := natDegree_map_le
  have hsmall : H.resultant F₀ H.natDegree F.natDegree =
      H.resultant (F₀ %ₘ H) H.natDegree H.natDegree := by
    have hN : H.natDegree≤F.natDegree := hd.trans_le hF
    let rr := F₀ %ₘ H
    let q := F₀ /ₘ H
    have hq : q.natDegree+H.natDegree≤F.natDegree := by
      rw [show q.natDegree=F₀.natDegree-H.natDegree from natDegree_divByMonic F₀ hH]
      omega
    calc
      _ = H.resultant (rr+H*q) H.natDegree F.natDegree := by
        rw [show rr+H*q=F₀ from modByMonic_add_div F₀ H]
      _ = H.resultant rr H.natDegree F.natDegree := resultant_add_mul_right _ _ _ _ _ hq le_rfl
      _ = H.resultant rr H.natDegree H.natDegree := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hN
        rw [hk,resultant_add_right_deg _ _ _ _ _ (natDegree_modByMonic_le _ hH),
          hH.coeff_natDegree,one_pow,one_mul]
  have Hres : H.resultant F₀ H.natDegree F.natDegree =
      (↑(p^(d*r):ℕ):R) * H.resultant U H.natDegree H.natDegree := by
    rw [hsmall,hrem,resultant_C_mul_right,hd,← Nat.cast_pow,← pow_mul,Nat.mul_comm r d]
  apply factorization_of_residue _ (hU_unit.mul hQ_unit)
  change f _ = _
  rw [← resultant_map_map]
  change G₀.resultant F₀ G.natDegree F.natDegree=_
  rw [hfac,hsum,resultant_mul_left _ _ _ _ hdeg,Hres,mul_assoc]

private theorem extract_digit {p A r : ℕ} [Fact p.Prime] (h : r+1≤A)
    (x : ZMod (p^A)) (v : ZMod (p^(r+1)))
    (hv : reducePow p A (r+1) h x=(↑(p^r:ℕ):ZMod (p^(r+1)))*v) :
    x=(↑(p^r:ℕ):ZMod (p^A))*((x.val/p^r:ℕ):ZMod (p^A)) ∧
      (↑(x.val/p^r:ℕ):ZMod p)=reducePrime p (r+1) (by omega) v := by
  have hp : p.Prime := Fact.out
  have hh : (x.val : ZMod (p^(r+1)))=((p^r*v.val:ℕ):ZMod (p^(r+1))) := by
    calc
      _ = reducePow p A (r+1) h x := by
        rw [← map_natCast (reducePow p A (r+1) h),ZMod.natCast_zmod_val]
      _ = _ := by rw [hv,Nat.cast_mul,ZMod.natCast_zmod_val]
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).1 hh
  change x.val ≡ p^r*v.val [MOD p^r*p] at hm
  have hd : p^r∣x.val :=
    ((Nat.ModEq.of_mul_right p hm).dvd_iff (dvd_refl _)).mpr (dvd_mul_right _ _)
  have hpD : p^r*(x.val/p^r)=x.val := by rw [mul_comm,Nat.div_mul_cancel hd]
  constructor
  · rw [← Nat.cast_mul,hpD,ZMod.natCast_zmod_val]
  · have hmul : p^r*(x.val/p^r) ≡ p^r*v.val [MOD p^r*p] := by
      rw [hpD]
      exact hm
    have hmod := Nat.ModEq.mul_left_cancel' (pow_ne_zero _ hp.ne_zero) hmul
    have hc := (ZMod.natCast_eq_natCast_iff _ _ p).2 hmod
    calc
      _ = (v.val : ZMod p) := hc
      _ = _ := by rw [← map_natCast (reducePrime p (r+1) (by omega)),ZMod.natCast_zmod_val]

/-- The normalized remainder only needs to be supplied at r+1
digits; the underlying factor of G is still lifted to d*r+1.
This deliberately does not divide a large resultant modulo a small
power. It divides each coefficient of a bounded monic remainder. -/
theorem exact_weight_of_first_digits {p d r : ℕ} [Fact p.Prime]
    (G F : ℤ[X]) (hG : G.Monic)
    (H : (ZMod (p^(d*r+1)))[X]) (hH : H.Monic)
    (hd0 : 0<d) (hd : H.natDegree=d) (hF : d≤F.natDegree)
    (V : (ZMod (p^(r+1)))[X]) (hV : V.natDegree<d)
    (hdiv : (G.map (Int.castRingHom (ZMod (p^(d*r+1))))) %ₘ H=0)
    (hprec : ((F.map (Int.castRingHom (ZMod (p^(d*r+1))))) %ₘ H).map
      (reducePow p (d*r+1) (r+1) (by
        exact Nat.succ_le_succ (by simpa using Nat.mul_le_mul_right r (show 1≤d by omega))))=C ((p^r:ℕ):ZMod (p^(r+1)))*V)
    (hVC : IsCoprime (H.map (reducePrime p (d*r+1) (by omega))) (V.map (reducePrime p (r+1) (by omega))))
    (hQC : IsCoprime
      (((G.map (Int.castRingHom (ZMod (p^(d*r+1))))) /ₘ H).map (reducePrime p (d*r+1) (by omega)))
      ((F.map (Int.castRingHom (ZMod (p^(d*r+1))))).map (reducePrime p (d*r+1) (by omega)))) :
    (G.resultant F G.natDegree F.natDegree).natAbs.factorization p=d*r := by
  let R := ZMod (p^(d*r+1))
  let A := (F.map (Int.castRingHom R)) %ₘ H
  let hprecLe : r+1≤d*r+1 := Nat.succ_le_succ (by simpa using Nat.mul_le_mul_right r (show 1≤d by omega))
  let U : R[X] := ∑ i ∈ range d, monomial i (((A.coeff i).val/p^r : ℕ):R)
  have hCoeff (i : ℕ) : U.coeff i=if i<d then (((A.coeff i).val/p^r:ℕ):R) else 0 := by
    change lcoeff R i (∑ j ∈ range d, monomial j (((A.coeff j).val/p^r : ℕ):R)) = _
    rw [map_sum]
    simp only [lcoeff_apply,coeff_monomial,Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp only [mem_range]
  have hx (i : ℕ) : A.coeff i=(↑(p^r:ℕ):R)*(((A.coeff i).val/p^r : ℕ):R) ∧
      (↑((A.coeff i).val/p^r:ℕ):ZMod p)=reducePrime p (r+1) (by omega) (V.coeff i) := by
    apply extract_digit hprecLe
    have he := congrArg (fun P : (ZMod (p^(r+1)))[X] => P.coeff i) hprec
    rw [coeff_map,coeff_C_mul] at he
    exact he
  have hU : U.natDegree≤d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hCoeff,ite_eq_right (by omega)]
  have hdA : A.natDegree<d := by
    have hne : H≠1 := by intro h; rw [h,natDegree_one] at hd; omega
    simpa only [hd] using natDegree_modByMonic_lt ((F.map (Int.castRingHom R))) hH hne
  have hAU : A=C ((p^r:ℕ):R)*U := by
    ext i
    rw [coeff_C_mul,hCoeff]
    by_cases hi : i<d
    · rw [ite_eq_left hi]
      exact (hx i).1
    · rw [ite_eq_right hi,mul_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hUV : U.map (reducePrime p (d*r+1) (by omega)) =
      V.map (reducePrime p (r+1) (by omega)) := by
    ext i
    rw [coeff_map,coeff_map,hCoeff]
    by_cases hi : i<d
    · rw [ite_eq_left hi,map_natCast]
      exact (hx i).2
    · rw [ite_eq_right hi,map_zero,coeff_eq_zero_of_natDegree_lt (hV.trans_le (Nat.le_of_not_gt hi)),map_zero]
  exact exact_weight_of_lift G F hG H U hH hd hF hU hdiv hAU (by rwa [hUV]) hQC

end Yamamura.Research.PrimePowerModularResultant
