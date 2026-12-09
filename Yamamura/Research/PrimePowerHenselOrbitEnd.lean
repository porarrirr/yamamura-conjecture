module

public import Yamamura.Research.PrimePowerHenselOrbitEval
public import Yamamura.Research.OddSquareUnitCancellation
import all Yamamura.Research.DiscriminantObstructions
import all Yamamura.Research.PAdicBandReduction
import all Yamamura.Research.BandResultantIntegration
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.PrimePowerHenselOrbitEnd

open Polynomial Finset BandResultantCompression MonicListRemainder
open PrimePowerModularResultant PrimePowerHenselOrbitCertificates PrimePowerHenselOrbitEval
open PAdicBandReduction OddSquareUnitCancellation

variable {p : ℕ} [Fact p.Prime]

private theorem primeP : p.Prime := Fact.out

private theorem geom_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : ℕ) : (geom R d).map f=geom S d := by
  simp [geom,Polynomial.map_sum]

private theorem geom_coprime_X (n : ℕ) : IsCoprime (geom (ZMod p) (n-1)) X := by
  let G := geom (ZMod p) (n-1)
  have h : G.eval 0=1 := by simp [G,geom,geom_sum_succ]
  have hr : G %ₘ X=1 := by
    simpa using (modByMonic_X_sub_C_eq_C_eval G 0).trans (congrArg C h)
  refine ⟨1,-(G/ₘ X),?_⟩
  have hh := modByMonic_add_div G X
  rw [hr] at hh
  linear_combination -hh

private theorem coprime_C_right {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c≠0) (A : (ZMod p)[X]) :
    IsCoprime A (C c) := by
  refine ⟨0,C c⁻¹,?_⟩
  rw [zero_mul,zero_add,← C_mul,inv_mul_cancel₀ hc,C_1]

/-- The actual integer critical product has valuation exactly the
degree of the isolated orbit. No large n-degree Sylvester matrix
or roots in a splitting field are evaluated. -/
theorem exact_valuation_of_active_orbit (o : Orbit) (hc : Certified p o) (e n : ℕ)
    (he : 1≤e) (hlo : o.m*p^e≤n) (hhi : n<(o.m+1)*p^e)
    (ht : o.T∣n) (hnp : n%p≠0) :
    (intCriticalProduct n).natAbs.factorization p=o.d := by
  let d := o.d
  let R := ZMod (o.highBase p)
  let H := o.poly R
  let G := geom ℤ (n-1)
  let F := clearedTruncatedLog n
  let a : Fin o.d := ⟨(e-1)%o.d,Nat.mod_lt _ hc.hd0⟩
  have hQ : 0<p^(e-1) := pow_pos (primeP (p:=p)).pos _
  have heQ : p^e=p*p^(e-1) := by rw [← pow_succ',Nat.sub_add_cancel he]
  have hbh : n/p^(e-1)<p*(o.m+1) := (Nat.div_lt_iff_lt_mul hQ).2 (by
    rw [heQ] at hhi
    simpa [mul_assoc,mul_comm p (o.m+1)] using hhi)
  let b : Fin p := ⟨n/p^(e-1)-p*o.m,by rw [Nat.mul_add,Nat.mul_one] at hbh; have := (primeP (p:=p)).pos; omega⟩
  let xs := prefixList p o a b (decide (e=1))
  let u : ZMod (p^2) := ↑(PAdicBandReduction.lcmRange n/p^e : ℕ)
  let V0 := polynomial (divided (p:=p) xs)
  let V := C u * V0
  have hbase : 1<o.highBase p := by
    unfold Orbit.highBase
    exact one_lt_pow₀ (primeP (p:=p)).one_lt (by omega)
  let : Fact (1<o.highBase p) := ⟨hbase⟩
  have hd0 : 0<d := hc.hd0
  have hq : 0<p^e := pow_pos (primeP (p:=p)).pos _
  have hm : o.m=d+1 := hc.hm.symm
  have hn : 0<n := by
    have hh := Nat.mul_pos (by omega : 0<o.m) hq
    omega
  have hd : H.natDegree=d := orbit_degree o hc
  have hH : H.Monic := orbit_monic o
  have hG : G.Monic := by
    rw [Monic,leadingCoeff,geom_natDegree]
    exact geom_coeff_top _
  have hFd : F.natDegree=n := by
    rw [← Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective),
      clearedTruncatedLog_map_rat,natDegree_C_mul,truncatedLog_natDegree hn]
    exact_mod_cast (PAdicBandReduction.lcmRange_pos n).ne'
  have hdF : d≤F.natDegree := by
    rw [hFd]
    exact (show d≤o.m by omega).trans ((Nat.le_mul_of_pos_right o.m hq).trans hlo)
  let F₀ := F.map (Int.castRingHom R)
  let G₀ := G.map (Int.castRingHom R)
  let Q := G₀ /ₘ H
  have hdiv : G₀ %ₘ H=0 := by
    unfold G₀ G
    rw [geom_map]
    exact high_divides_geom o hc hn ht
  let f : R →+* ZMod p := reducePrime p (d*1+1) (by omega)
  let f₂ : R →+* ZMod (p^2) := reducePow p (d*1+1) 2 (by omega)
  have hFd₂ : (F₀.map f₂)=F.map (Int.castRingHom (ZMod (p^2))) := by
    change (F.map (Int.castRingHom R)).map f₂=_
    rw [Polynomial.map_map (Int.castRingHom R) f₂ F, RingHom.ext_int (f₂.comp _) _]
  have hprec : (F₀ %ₘ H).map f₂=C (p:ZMod (p^2))*V := by
    rw [map_modByMonic f₂ hH,hFd₂,show H.map f₂=o.poly (ZMod (p^2)) from map_poly o f₂]
    exact actual_two_digits o hc e n he hlo hhi
  have hlen : (divided (p:=p) xs).length≤d := by
    have hh := hc.hdigit a b (decide (e=1))
    simp only [cell,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1.1
  have hV : V.natDegree<d :=
    (natDegree_C_mul_le _ _).trans_lt ((polynomial_degree_le _).trans_lt (by omega))
  have hLo : p^e≤n := by
    have hh := Nat.le_mul_of_pos_left (p^e) (show 0<o.m by omega)
    exact hh.trans hlo
  have hHi : n<p^(e+1) := by
    rw [pow_succ']
    exact hhi.trans_le (Nat.mul_le_mul_right _ (by have := hc.hm8; omega))
  have hu1 : castPrime p u≠0 := by
    change castPrime p (↑(PAdicBandReduction.lcmRange n/p^e : ℕ))≠0
    rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
    exact prime_not_dvd_lcmRange_div_pow (primeP (p:=p)) hLo hHi
  have hVC : IsCoprime (H.map f) (V.map (castPrime p)) := by
    rw [show H.map f=o.poly (ZMod p) from map_poly o f,show V=C u*V0 from rfl,Polynomial.map_mul (castPrime p),Polynomial.map_C]
    have hV0 : V0.map (castPrime p)=polynomial ((divided (p:=p) xs).map (castPrime p)) := (polynomial_map _ _).symm
    rw [hV0]
    exact (coprime_C_right hu1 _).mul_right (digit_coprime o hc a b (decide (e=1)))
  have hfac : G₀=H*Q := by
    have hh := modByMonic_add_div G₀ H
    rwa [hdiv,zero_add,eq_comm] at hh
  let G1 := geom (ZMod p) (n-1)
  have hG1 : G₀.map f=G1 := by unfold G₀ G G1; rw [geom_map (Int.castRingHom R),geom_map f]
  have hmul : G1=(H.map f)*(Q.map f) := by
    have hh := congrArg (Polynomial.map f) hfac
    rwa [hG1,Polynomial.map_mul f] at hh
  have hsep : G1.Separable := by
    have hnp : (n:ZMod p)≠0 := by
      rwa [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
    have hh : G1*(X-1)=(X: (ZMod p)[X])^n-1 := by
      simpa only [G1,geom,Nat.sub_add_cancel (show 1≤n by omega)] using
        geom_sum_mul (X : (ZMod p)[X]) n
    apply (separable_X_pow_sub_C (1:ZMod p) hnp one_ne_zero).of_dvd
    exact ⟨X-1,(by simpa only [C_1] using hh.symm)⟩
  have hQH : IsCoprime (Q.map f) (H.map f) :=
    (show ((H.map f)*(Q.map f)).Separable from hmul ▸ hsep).isCoprime.symm
  have hQX : IsCoprime (Q.map f) X := by
    have hh : IsCoprime G1 X := geom_coprime_X n
    rw [hmul] at hh
    exact hh.of_mul_left_right
  have hBand : n/p^e=o.m := by
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).2 hhi)
    · exact (Nat.le_div_iff_mul_le hq).2 hlo
  have hHBand : H.map f=monicBand p o.m := by
    rw [show H.map f=o.poly (ZMod p) from map_poly o f]
    unfold Orbit.poly
    rw [hc.hband,poly_euclidean,BandExecutableCertificate.polynomial_band _
      (by omega) (by have := hc.hm8; omega)]
  obtain ⟨c,hc0,hFshape⟩ := cleared_shape (p:=p) (e:=e) (n:=n) (primeP (p:=p)) he hLo hHi
  rw [hBand,← hHBand] at hFshape
  have hFmap : F₀.map f = F.map (Int.castRingHom (ZMod p)) := by
    unfold F₀
    rw [Polynomial.map_map (Int.castRingHom R) f F, RingHom.ext_int (f.comp _) _]
  have hQC : IsCoprime (Q.map f) (F₀.map f) := by
    rw [hFmap]
    change IsCoprime (Q.map f) ((clearedTruncatedLog n).map (Int.castRingHom (ZMod p)))
    rw [hFshape]
    exact ((coprime_C_right hc0 _).mul_right (hQX.mul_right hQH)).pow_right
  have hprec' : (F₀ %ₘ H).map f₂=C ((p^1:ℕ):ZMod (p^2))*V := by
    rw [Nat.pow_one]
    exact hprec
  have hv := exact_weight_of_first_digits (p:=p) (d:=d) (r:=1) G F hG H hH
    hd0 hd hdF V hV hdiv hprec' hVC hQC
  have hcrit : intCriticalProduct n=G.resultant F G.natDegree F.natDegree := by
    unfold intCriticalProduct
    rw [show scaledTruncatedLog n=F from rfl]
    have hGG : geomSum (R:=ℤ) n=G := by
      unfold G geom geomSum
      rw [Nat.sub_add_cancel (show 1≤n by omega)]
    have hev : Even (n*(n-1)) := by exact (Nat.even_mul_pred_self n)
    rw [hGG,resultant_comm,hev.neg_one_pow,one_mul,show G.natDegree=n-1 from geom_natDegree _,hFd]
  simpa only [hcrit,mul_one] using hv

theorem discr_nonsquare_of_active_orbit (o : Orbit) (hc : Certified p o) (e s : ℕ)
    (he : 1≤e) (hs : s%2=1) (hsp : s%p≠0)
    (hlo : o.m*p^e≤s^2) (hhi : s^2<(o.m+1)*p^e) (ht : o.T∣s^2) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  have hnp : s^2%p≠0 := by
    rw [ne_eq,← Nat.dvd_iff_mod_eq_zero]
    intro hd
    exact hsp (Nat.dvd_iff_mod_eq_zero.1 ((primeP (p:=p)).dvd_of_dvd_pow hd))
  have hv := exact_valuation_of_active_orbit o hc e (s^2) he hlo hhi ht hnp
  intro hD
  obtain ⟨x,hx⟩ := intCriticalProduct_square_of_odd_square_disc s hs hD
  have hx0 : x≠0 := by
    intro h
    rw [h,mul_zero] at hx
    rw [hx,Int.natAbs_zero,Nat.factorization_zero,Finsupp.zero_apply] at hv
    exact hc.hd0.ne' hv.symm
  have habs : x.natAbs≠0 := Int.natAbs_ne_zero.mpr hx0
  rw [hx,Int.natAbs_mul,Nat.factorization_mul habs habs,Finsupp.add_apply] at hv
  obtain ⟨j,hj⟩ := hc.hodd
  omega

end Yamamura.Research.PrimePowerHenselOrbitEnd
