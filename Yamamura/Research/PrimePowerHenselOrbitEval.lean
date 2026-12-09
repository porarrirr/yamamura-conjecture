module

public import Yamamura.Research.PrimePowerHenselOrbitCertificates
import all Yamamura.Research.PAdicBandReduction
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.PrimePowerHenselOrbitEval

open Polynomial Finset MonicListRemainder BandResultantCompression
open PrimePowerModularResultant
open PrimePowerTwoLayerPrefix PrimePowerHenselOrbitCertificates
open PAdicBandReduction

variable {p : ℕ} [Fact p.Prime]

private theorem primeP : p.Prime := Fact.out
local instance : Fact (1 < p^2) := ⟨one_lt_pow₀ (primeP (p:=p)).one_lt (by decide)⟩


@[simp] theorem map_poly {K S : Type*} [CommRing K] [CommRing S]
    (o : Orbit) (f : K →+* S) : (o.poly K).map f=o.poly S := by
  unfold Orbit.poly Orbit.tail
  rw [← polynomial_map]
  simp [List.map_map,Function.comp_def]

theorem orbit_monic {K : Type*} [CommRing K] [Nontrivial K] (o : Orbit) :
    (o.poly K).Monic := monic_head _

theorem orbit_degree {K : Type*} [CommRing K] [Nontrivial K] (o : Orbit) (hc : Certified p o) :
    (o.poly K).natDegree=o.d := by
  unfold Orbit.poly Orbit.tail
  rw [polynomial_natDegree_of_head one_ne_zero,List.length_map,hc.hd]

private theorem mk_rem {K : Type*} [CommRing K] (H P : K[X]) (hm : H.Monic) :
    (AdjoinRoot.mk H) (P %ₘ H)=(AdjoinRoot.mk H) P := by
  rw [← AdjoinRoot.modByMonicHom_mk hm]
  exact AdjoinRoot.mk_leftInverse hm _

/-- The exact high-precision orbit factor divides the geometric
polynomial at every multiple of its certified order. -/
theorem high_divides_geom (o : Orbit) (hc : Certified p o) {n : ℕ} (hn : 0<n) (ht : o.T∣n) :
    (geom (ZMod (o.highBase p)) (n-1)) %ₘ o.poly (ZMod (o.highBase p))=0 := by
  let K := ZMod (o.highBase p)
  let bs := o.tail K
  let H := o.poly K
  have hbase : 1<o.highBase p := by
    unfold Orbit.highBase
    exact one_lt_pow₀ (primeP (p:=p)).one_lt (by omega)
  let : Fact (1<o.highBase p) := ⟨hbase⟩
  have hm : H.Monic := orbit_monic o
  have hbs : 0<bs.length := by simpa [bs,Orbit.tail,hc.hd] using hc.hd0
  let f := AdjoinRoot.mk H
  let x := f X
  have he := represent_fast bs hbs o.T
  change represent (fastLists (o.tail (ZMod (o.highBase p))) o.T)=fast H o.T at he
  rw [hc.hlarge] at he
  have he1 : (fast H o.T).1=1 := by
    simpa [represent,polynomial] using (congrArg Prod.fst he).symm
  have he2 : (fast H o.T).2=0 := by
    simpa [represent,polynomial] using (congrArg Prod.snd he).symm
  obtain ⟨h1,h2⟩ := fast_correct_quotient H hm o.T
  rw [he1,map_one,map_pow] at h1
  rw [he2,map_zero,map_sum] at h2
  simp only [map_pow] at h2
  have hx : x^o.T=1 := h1.symm
  have hg : geometric x o.T=0 := h2.symm
  obtain ⟨k,hk⟩ := ht
  have hh : f (geom K (n-1))=f 0 := by
    simp only [geom,map_sum,map_pow,map_zero,Nat.sub_add_cancel (show 1≤n by omega)]
    change geometric x n=0
    rw [hk,geometric_mul_of_pow_eq_one x o.T hx k,hg,mul_zero]
  have h := congrArg (AdjoinRoot.modByMonicHom hm) hh
  change (AdjoinRoot.modByMonicHom hm) (AdjoinRoot.mk H (geom K (n-1))) =
    (AdjoinRoot.modByMonicHom hm) (AdjoinRoot.mk H 0) at h
  simpa only [AdjoinRoot.modByMonicHom_mk,zero_modByMonic] using h

private theorem prefix_eval (bs w : List (ZMod (p^2))) (hb : 0<bs.length)
    (first : Bool) (N : ℕ) :
    let H := polynomial (1::bs)
    let f := AdjoinRoot.mk H
    let z := f (polynomial w)
    f (polynomial (prefixPair (p:=p) bs w first N).1)=z^N ∧
      f (polynomial (prefixPair (p:=p) bs w first N).2)=
        f (C (if first then (↑p : ZMod (p^2)) else 0)) + ∑ j ∈ range N, f (C (coefficient p (j+1))) * z^(j+1) := by
  dsimp only
  let H := polynomial (1::bs)
  let f := AdjoinRoot.mk H
  let z := f (polynomial w)
  have hm : H.Monic := monic_head _
  change f _=z^N ∧ f _=_
  induction N with
  | zero =>
    change f (polynomial [1])=z^0 ∧ f (polynomial [if first then (↑p : ZMod (p^2)) else 0]) =
      f (C (if first then (↑p : ZMod (p^2)) else 0)) + ∑ j ∈ range 0, _
    simp only [polynomial,List.length_nil,pow_zero,mul_one,add_zero,C_1,map_one,true_and]
    exact (add_zero _).symm
  | succ N ih =>
    have h1 : f (polynomial (remainder bs (times (prefixPair (p:=p) bs w first N).1 w)))=z^(N+1) := by
      rw [remainder_correct _ _ hb,mk_rem H _ hm,polynomial_times,map_mul,ih.1,pow_succ z N]
    constructor
    · exact h1
    · simp only [prefixPair,polynomial_plus,polynomial_map_mul,map_add,map_mul,h1,ih.2,sum_range_succ]
      ring

private theorem quotient_cycle (o : Orbit) (hc : Certified p o) :
    let H := o.poly (ZMod (p^2))
    let x := AdjoinRoot.mk H X
    x^(p^o.d)=x := by
  dsimp only
  let bs := o.tail (ZMod (p^2))
  let H := o.poly (ZMod (p^2))
  let f := AdjoinRoot.mk H
  have hb : 0<bs.length := by simpa [bs,Orbit.tail,hc.hd] using hc.hd0
  have he := congrArg Prod.fst (represent_fast bs hb (p^o.d))
  change polynomial (fastLists bs (p^o.d)).1=(fast H (p^o.d)).1 at he
  rw [show (fastLists bs (p^o.d)).1=[1,0] from hc.hcycle] at he
  have hv : (fast H (p^o.d)).1=X := by
    simpa [polynomial] using he.symm
  have hh := (fast_correct_quotient H (orbit_monic o) (p^o.d)).1
  rw [hv,map_pow] at hh
  exact hh.symm

private theorem reduce_iterated_pow (p : ℕ) {K : Type*} [CommMonoid K] {d : ℕ} (x : K)
    (h : x^(p^d)=x) (j : ℕ) :
    x^(p^j)=x^(p^(j%d)) := by
  have hb (a k : ℕ) : x^(p^(a+d*k))=x^(p^a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,show a+d*k+d=d+(a+d*k) by omega,pow_add,pow_mul,h,ih]
  conv_lhs => rw [← Nat.mod_add_div j d]
  exact hb (j%d) (j/d)

/-- Convert the bounded list prefix to the remainder of the actual
integer cleared polynomial at the first two digits. -/
theorem actual_two_digits (o : Orbit) (hc : Certified p o) (e n : ℕ) (he : 1≤e)
    (hlo : o.m*p^e≤n) (hhi : n<(o.m+1)*p^e) :
    let a : Fin o.d := ⟨(e-1)%o.d, Nat.mod_lt _ hc.hd0⟩
    let b : Fin p := ⟨n/p^(e-1)-p*o.m, by
      have hQ : 0<p^(e-1) := pow_pos (primeP (p:=p)).pos _
      have heQ : p^e=p*p^(e-1) := by rw [← pow_succ',Nat.sub_add_cancel he]
      have hh := (Nat.div_lt_iff_lt_mul hQ).2 (show n<(p*(o.m+1))*p^(e-1) by
        rw [heQ] at hhi
        simpa [mul_assoc,mul_comm p (o.m+1)] using hhi)
      rw [Nat.mul_add,Nat.mul_one] at hh
      have hp := (primeP (p:=p)).pos
      omega⟩
    let r := prefixList p o a b (decide (e=1))
    let u : ZMod (p^2) := ↑(lcmRange n/p^e : ℕ)
    ((clearedTruncatedLog n).map (Int.castRingHom (ZMod (p^2)))) %ₘ o.poly (ZMod (p^2)) =
      C (p:ZMod (p^2)) * (C u * polynomial (divided (p:=p) r)) := by
  dsimp only
  let K := ZMod (p^2)
  let H := o.poly K
  let bs := o.tail K
  let f := AdjoinRoot.mk H
  let x := f X
  let u : K := ↑(lcmRange n/p^e : ℕ)
  let j := e-1
  let a : Fin o.d := ⟨j%o.d,Nat.mod_lt _ hc.hd0⟩
  have hQ : 0<p^(e-1) := pow_pos (primeP (p:=p)).pos _
  have heQ : p^e=p*p^(e-1) := by rw [← pow_succ', Nat.sub_add_cancel he]
  have hhh : n/p^(e-1)<p*(o.m+1) := (Nat.div_lt_iff_lt_mul hQ).2 (by
    rw [heQ] at hhi
    simpa [mul_assoc,mul_comm p (o.m+1)] using hhi)
  have hll : p*o.m≤n/p^(e-1) := (Nat.le_div_iff_mul_le hQ).2 (by
    rw [heQ] at hlo
    simpa [mul_assoc,mul_comm p o.m] using hlo)
  let b : Fin p := ⟨n/p^(e-1)-p*o.m,by rw [Nat.mul_add,Nat.mul_one] at hhh; omega⟩
  have hN : p*o.m+b.val=n/p^(e-1) := by dsimp [b]; omega
  let xs := prefixList p o a b (decide (e=1))
  let V := divided (p:=p) xs
  change _=C (p:K)*(C u*polynomial V)
  have hm : H.Monic := orbit_monic o
  have hb : 0<bs.length := by simpa [bs,Orbit.tail,hc.hd] using hc.hd0
  have hFLo : p^e≤n := by
    have hmul := Nat.mul_le_mul_right (p^e) (show 1≤o.m by have := hc.hm; omega)
    simpa only [one_mul] using hmul.trans hlo
  have hFHi : n<p^(e+1) := by
    rw [pow_succ']
    exact hhi.trans_le (Nat.mul_le_mul_right _ (by have := hc.hm8; omega))
  have hT := cleared_prefix_poly e n he hFLo hFHi
  dsimp only at hT
  have hdigit := hc.hdigit a b (decide (e=1))
  simp only [cell,Bool.and_eq_true,decide_eq_true_eq] at hdigit
  have hxs : xs=V.map ((p:K)*·) := hdigit.1.2
  have hxsP := congrArg (polynomial (K:=K)) hxs
  rw [polynomial_map_mul] at hxsP
  have hlen : V.length≤o.d := hdigit.1.1
  have hlen1 : (polynomial V).natDegree<o.d :=
    (polynomial_degree_le _).trans_lt (by have := hc.hd0; omega)
  have hdegree : (C (p:K)*(C u*polynomial V)).natDegree<H.natDegree := by
    have hle := (natDegree_C_mul_le (p:K) (C u*polynomial V)).trans (natDegree_C_mul_le _ _)
    exact hle.trans_lt (show (polynomial V).natDegree < H.natDegree by
      rw [show H.natDegree=o.d from orbit_degree o hc]
      exact hlen1)
  have hR : (C (p:K)*(C u*polynomial V)) %ₘ H = C (p:K)*(C u*polynomial V) :=
    (modByMonic_eq_self_iff hm).2 (degree_lt_degree hdegree)
  let w := (fastLists bs (p^a.val)).1
  have hW : f (polynomial w)=x^(p^a.val) := by
    have hh := congrArg Prod.fst (represent_fast bs hb (p^a.val))
    change polynomial w=(fast H (p^a.val)).1 at hh
    rw [hh]
    simpa only [map_pow,x,f] using (fast_correct_quotient H hm (p^a.val)).1
  have hE : x^(p^(e-1))=f (polynomial w) := by
    rw [hW]
    exact reduce_iterated_pow p x (quotient_cycle o hc) _
  have hpr := prefix_eval bs w hb (decide (e=1)) (p*o.m+b.val)
  dsimp only at hpr
  have hformal : f (polynomial xs) =
      f (C (if decide (e=1) then (↑p:K) else 0)) +
        ∑ j ∈ range (n/p^(e-1)), f (C (coefficient p (j+1)) * X^((j+1)*p^(e-1))) := by
    rw [← hN]
    change f (polynomial (prefixPair (p:=p) bs w (decide (e=1)) (p*o.m+b.val)).2) = _
    have hpr' : f (polynomial (prefixPair (p:=p) bs w (decide (e=1)) (p*o.m+b.val)).2) = _ := hpr.2
    refine hpr'.trans ?_
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul,map_pow,Nat.mul_comm (i+1),pow_mul]
    change _ = f (C (coefficient p (i+1)))*(x^(p^(e-1)))^(i+1)
    rw [hE]
    rfl
  have hwhole : f ((clearedTruncatedLog n).map (Int.castRingHom K))=f (C (p:K)*(C u*polynomial V)) := by
    rw [hT, map_mul,map_add,map_sum]
    rw [← hformal,hxsP]
    simp only [map_mul]
    change f (C u) * (f (C (p:K)) * f (polynomial V)) = _
    ring
  have hrem := congrArg (AdjoinRoot.modByMonicHom hm) hwhole
  change _= (C (p:K)*(C u*polynomial V)) %ₘ H at hrem
  exact hrem.trans hR

end Yamamura.Research.PrimePowerHenselOrbitEval
