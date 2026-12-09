module

public import Yamamura.Research.ElevenHenselOrbitCertificates
import all Yamamura.Research.PAdicBandReduction
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.ElevenHenselOrbitEval

open Polynomial Finset MonicListRemainder BandResultantCompression
open PrimePowerModularResultant
open ElevenOddOrbits ElevenTwoLayerPrefix ElevenHenselOrbitCertificates
open PAdicBandReduction

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (1<(121:ℕ)) := ⟨by decide⟩

@[simp] theorem map_poly {K S : Type*} [CommRing K] [CommRing S]
    (o : Orbit) (f : K →+* S) : (o.poly K).map f=o.poly S := by
  unfold Orbit.poly Orbit.tail
  rw [← polynomial_map]
  simp [List.map_map,Function.comp_def]

theorem orbit_monic {K : Type*} [CommRing K] [Nontrivial K] (o : Orbit) :
    (o.poly K).Monic := monic_head _

theorem orbit_degree {K : Type*} [CommRing K] [Nontrivial K] (o : Orbit) (hc : Certified o) :
    (o.poly K).natDegree=o.d := by
  unfold Orbit.poly Orbit.tail
  rw [polynomial_natDegree_of_head one_ne_zero,List.length_map,hc.hd]

private theorem mk_rem {K : Type*} [CommRing K] (H P : K[X]) (hm : H.Monic) :
    (AdjoinRoot.mk H) (P %ₘ H)=(AdjoinRoot.mk H) P := by
  rw [← AdjoinRoot.modByMonicHom_mk hm]
  exact AdjoinRoot.mk_leftInverse hm _

/-- The exact high-precision orbit factor divides the geometric
polynomial at every multiple of its certified order. -/
theorem high_divides_geom (o : Orbit) (hc : Certified o) {n : ℕ} (hn : 0<n) (ht : o.T∣n) :
    (geom (ZMod o.highBase) (n-1)) %ₘ o.poly (ZMod o.highBase)=0 := by
  let K := ZMod o.highBase
  let bs := o.tail K
  let H := o.poly K
  have hbase : 1<o.highBase := by
    unfold Orbit.highBase
    exact one_lt_pow₀ (by decide) (by omega)
  let : Fact (1<o.highBase) := ⟨hbase⟩
  have hm : H.Monic := orbit_monic o
  have hbs : 0<bs.length := by simpa [bs,Orbit.tail,hc.hd] using hc.hd0
  let f := AdjoinRoot.mk H
  let x := f X
  have he := represent_fast bs hbs o.T
  change represent (fastLists (o.tail (ZMod o.highBase)) o.T)=fast H o.T at he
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

private theorem prefix_eval (bs w : List (ZMod 121)) (hb : 0<bs.length)
    (first : Bool) (N : ℕ) :
    let H := polynomial (1::bs)
    let f := AdjoinRoot.mk H
    let z := f (polynomial w)
    f (polynomial (prefixPair bs w first N).1)=z^N ∧
      f (polynomial (prefixPair bs w first N).2)=
        f (C (if first then 11 else 0)) + ∑ j ∈ range N, f (C (coefficient (j+1):ZMod 121)) * z^(j+1) := by
  dsimp only
  let H := polynomial (1::bs)
  let f := AdjoinRoot.mk H
  let z := f (polynomial w)
  have hm : H.Monic := monic_head _
  change f _=z^N ∧ f _=_
  induction N with
  | zero =>
    change f (polynomial [1])=z^0 ∧ f (polynomial [if first then 11 else 0]) =
      f (C (if first then 11 else 0)) + ∑ j ∈ range 0, _
    simp only [polynomial,List.length_nil,pow_zero,mul_one,add_zero,C_1,map_one,true_and]
    exact (add_zero _).symm
  | succ N ih =>
    have h1 : f (polynomial (remainder bs (times (prefixPair bs w first N).1 w)))=z^(N+1) := by
      rw [remainder_correct _ _ hb,mk_rem H _ hm,polynomial_times,map_mul,ih.1,pow_succ]
    constructor
    · exact h1
    · simp only [prefixPair,polynomial_plus,polynomial_map_mul,map_add,map_mul,h1,ih.2,sum_range_succ]
      ring

private theorem quotient_cycle (o : Orbit) (hc : Certified o) :
    let H := o.poly (ZMod 121)
    let x := AdjoinRoot.mk H X
    x^(11^o.d)=x := by
  dsimp only
  let bs := o.tail (ZMod 121)
  let H := o.poly (ZMod 121)
  let f := AdjoinRoot.mk H
  have hb : 0<bs.length := by simpa [bs,Orbit.tail,hc.hd] using hc.hd0
  have he := congrArg Prod.fst (represent_fast bs hb (11^o.d))
  change polynomial (fastLists bs (11^o.d)).1=(fast H (11^o.d)).1 at he
  rw [show (fastLists bs (11^o.d)).1=[1,0] from hc.hcycle] at he
  have hv : (fast H (11^o.d)).1=X := by
    simpa [polynomial] using he.symm
  have hh := (fast_correct_quotient H (orbit_monic o) (11^o.d)).1
  rw [hv,map_pow] at hh
  exact hh.symm

private theorem reduce_iterated_pow {K : Type*} [CommMonoid K] {d : ℕ} (x : K)
    (h : x^(11^d)=x) (j : ℕ) :
    x^(11^j)=x^(11^(j%d)) := by
  have hb (a k : ℕ) : x^(11^(a+d*k))=x^(11^a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,show a+d*k+d=d+(a+d*k) by omega,pow_add,pow_mul,h,ih]
  conv_lhs => rw [← Nat.mod_add_div j d]
  exact hb (j%d) (j/d)

/-- Convert the bounded list prefix to the remainder of the actual
integer cleared polynomial at the first two digits. -/
theorem actual_two_digits (o : Orbit) (hc : Certified o) (e n : ℕ) (he : 1≤e)
    (hlo : o.m*11^e≤n) (hhi : n<(o.m+1)*11^e) :
    let a : Fin o.d := ⟨(e-1)%o.d, Nat.mod_lt _ hc.hd0⟩
    let b : Fin 11 := ⟨n/11^(e-1)-11*o.m, by
      have hQ : 0<11^(e-1) := by positivity
      have heQ : 11^e=11*11^(e-1) := by rw [← pow_succ',Nat.sub_add_cancel he]
      have hh := (Nat.div_lt_iff_lt_mul hQ).2 (show n<(11*(o.m+1))*11^(e-1) by
        rw [heQ] at hhi
        simpa [mul_assoc,mul_comm 11 (o.m+1)] using hhi)
      omega⟩
    let r := prefixList o a b (decide (e=1))
    let u : ZMod 121 := ↑(lcmRange n/11^e : ℕ)
    ((clearedTruncatedLog n).map (Int.castRingHom (ZMod 121))) %ₘ o.poly (ZMod 121) =
      C 11 * (C u * polynomial (divided r)) := by
  dsimp only
  let K := ZMod 121
  let H := o.poly K
  let bs := o.tail K
  let f := AdjoinRoot.mk H
  let x := f X
  let u : K := ↑(lcmRange n/11^e : ℕ)
  let j := e-1
  let a : Fin o.d := ⟨j%o.d,Nat.mod_lt _ hc.hd0⟩
  have hQ : 0<11^(e-1) := by positivity
  have heQ : 11^e=11*11^(e-1) := by rw [← pow_succ', Nat.sub_add_cancel he]
  have hhh : n/11^(e-1)<11*(o.m+1) := (Nat.div_lt_iff_lt_mul hQ).2 (by
    rw [heQ] at hhi
    simpa [mul_assoc,mul_comm 11 (o.m+1)] using hhi)
  have hll : 11*o.m≤n/11^(e-1) := (Nat.le_div_iff_mul_le hQ).2 (by
    rw [heQ] at hlo
    simpa [mul_assoc,mul_comm 11 o.m] using hlo)
  let b : Fin 11 := ⟨n/11^(e-1)-11*o.m,by omega⟩
  have hN : 11*o.m+b.val=n/11^(e-1) := by dsimp [b]; omega
  let xs := prefixList o a b (decide (e=1))
  let V := divided xs
  change _=C 11*(C u*polynomial V)
  have hm : H.Monic := orbit_monic o
  have hb : 0<bs.length := by simpa [bs,Orbit.tail,hc.hd] using hc.hd0
  have hFLo : 11^e≤n := by
    have hmul := Nat.mul_le_mul_right (11^e) (show 1≤o.m by have := hc.hm; omega)
    simpa only [one_mul] using hmul.trans hlo
  have hFHi : n<9*11^e :=
    hhi.trans_le (Nat.mul_le_mul_right _ (show o.m+1≤9 from hc.hm8))
  have hT := cleared_prefix_poly e n he hFLo hFHi
  dsimp only at hT
  have hdigit := hc.hdigit a b (decide (e=1))
  simp only [cell,Bool.and_eq_true,decide_eq_true_eq] at hdigit
  have hxs : xs=V.map ((11:K)*·) := hdigit.1.2
  have hxsP := congrArg (polynomial (K:=K)) hxs
  rw [polynomial_map_mul] at hxsP
  have hlen : V.length≤o.d := hdigit.1.1
  have hlen1 : (polynomial V).natDegree<o.d :=
    (polynomial_degree_le _).trans_lt (by have := hc.hd0; omega)
  have hdegree : (C 11*(C u*polynomial V)).natDegree<H.natDegree := by
    have hle := (natDegree_C_mul_le (11:K) (C u*polynomial V)).trans (natDegree_C_mul_le _ _)
    exact hle.trans_lt (by rwa [orbit_degree o hc])
  have hR : (C 11*(C u*polynomial V)) %ₘ H = C 11*(C u*polynomial V) :=
    (modByMonic_eq_self_iff hm).2 (degree_lt_degree hdegree)
  let w := (fastLists bs (11^a.val)).1
  have hW : f (polynomial w)=x^(11^a.val) := by
    have hh := congrArg Prod.fst (represent_fast bs hb (11^a.val))
    change polynomial w=(fast H (11^a.val)).1 at hh
    rw [hh]
    simpa only [map_pow,x,f] using (fast_correct_quotient H hm (11^a.val)).1
  have hE : x^(11^(e-1))=f (polynomial w) := by
    rw [hW]
    exact reduce_iterated_pow x (quotient_cycle o hc) _
  have hpr := prefix_eval bs w hb (decide (e=1)) (11*o.m+b.val)
  dsimp only at hpr
  have hformal : f (polynomial xs) =
      f (C (if decide (e=1) then (↑(11:ℕ):K) else 0)) +
        ∑ j ∈ range (n/11^(e-1)), f (C (coefficient (j+1):K) * X^((j+1)*11^(e-1))) := by
    rw [← hN]
    change f (polynomial (prefixPair bs w (decide (e=1)) (11*o.m+b.val)).2) = _
    have hpr' : f (polynomial (prefixPair bs w (decide (e=1)) (11*o.m+b.val)).2) = _ := hpr.2
    refine hpr'.trans ?_
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul,map_pow,Nat.mul_comm (i+1),pow_mul]
    change _ = f (C (coefficient (i+1):K))*(x^(11^(e-1)))^(i+1)
    rw [hE]
    rfl
  have hwhole : f ((clearedTruncatedLog n).map (Int.castRingHom K))=f (C 11*(C u*polynomial V)) := by
    rw [hT, map_mul,map_add,map_sum]
    rw [← hformal,hxsP]
    simp only [map_mul]
    change f (C u) * (f (C 11) * f (polynomial V)) = _
    ring
  have hrem := congrArg (AdjoinRoot.modByMonicHom hm) hwhole
  change _= (C 11*(C u*polynomial V)) %ₘ H at hrem
  exact hrem.trans hR

end Yamamura.Research.ElevenHenselOrbitEval
