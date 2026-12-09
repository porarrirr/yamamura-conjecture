module

public import Yamamura.Research.BandExecutableCertificate
public import Yamamura.Research.BandResultantIntegration
import all Yamamura.Research.BandResultantIntegration
import all Yamamura.Research.DiscriminantObstructions
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.OddSquareUnitCancellation

open Polynomial
open BandResultantCompression BandExecutableCertificate

/-- Cancel the square degree in the rationals, then use that an
integer that is a rational square is an integer square. In
particular the equality is not divided by zero in ZMod p. -/
theorem intCriticalProduct_square_of_odd_square_disc (s : ℕ) (hs : s%2=1)
    (hD : IsSquare (Yamamura.truncatedLog (s^2)).discr) :
    IsSquare (intCriticalProduct (s^2)) := by
  have hs0 : (s:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hn4 : s^2%4=1 := by
    have h : s=2*(s/2)+1 := by omega
    conv_lhs => rw [h]
    rw [show (2*(s/2)+1)^2=4*((s/2)^2+s/2)+1 by ring]
    omega
  have hI := isSquare_int_of_isSquare_discr_mod_four_one hn4 hD
  have hQ := hI.map (Int.castRingHom ℚ)
  simp only [map_mul,Int.coe_castRingHom,Int.cast_natCast,pow_two,Nat.cast_mul] at hQ
  have hS := hQ.div (IsSquare.mul_self (s:ℚ))
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hs0 hs0)] at hS
  rw [pow_two]
  exact Rat.isSquare_intCast_iff.mp hS

/-- Unit certificates for actual odd-square degrees in arbitrary
leading p-adic bands. No coprimality hypothesis on s is needed. -/
theorem discr_nonsquare_of_reduced_band_residue {p e s : ℕ} [Fact p.Prime]
    (he : 1≤e) (hlo : p^e≤s^2) (hhi : s^2<p^(e+1)) (hs : s%2=1)
    (hm2 : 2≤s^2/p^e)
    (hw : ¬ IsSquare (bandResidue p e (s^2))) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  let n := s^2
  let q := p^e
  let m := n/q
  let H := monicBand p m
  let F := PAdicBandReduction.clearedTruncatedLog n
  have hp : p.Prime := Fact.out
  have hq : 0<q := pow_pos hp.pos _
  have hm : 0<m := Nat.div_pos hlo hq
  have hmp : m<p := by
    rw [Nat.div_lt_iff_lt_mul hq]
    have hP : p^(e+1)=p*q := by dsimp only [q]; rw [pow_succ']
    rw [← hP]
    exact hhi
  have hnn : 0<n := by omega
  have hn2 : n%2=1 := by dsimp [n]; rw [pow_two,Nat.mul_mod,hs]
  have hdE : Even (n-1) := ⟨(n-1)/2,by omega⟩
  obtain ⟨hMon,hd⟩ := monicBand_monic_degree hm hmp
  change H.Monic at hMon
  change H.natDegree=m-1 at hd
  have hN : (H.natDegree+1)*q≤n := by
    rw [hd,Nat.sub_add_cancel hm]
    exact Nat.div_mul_le_self _ _
  have hHd : H.natDegree≤n-1 := by rw [hd]; exact Nat.sub_le_sub_right (Nat.div_le_self _ _) _
  have hGeom : geom ℤ (n-1)=geomSum n := by
    unfold geom geomSum
    rw [Nat.sub_add_cancel (show 1≤n by omega)]
  obtain ⟨c,hc,hF⟩ := cleared_shape hp he hlo hhi
  have hR := compressed_mod_prime (n-1) e n hdE H hMon hHd hN c hc F hF
  rw [hGeom] at hR
  change ((intCriticalProduct n : ℤ):ZMod p)=_ at hR
  have hrem := fast_geom_remainder H hMon (n-1)
  rw [Nat.sub_add_cancel (show 1≤n by omega)] at hrem
  have hr := bandResidue_eq (p:=p) e n hm2 hmp
  change bandResidue p e n=H.resultant (fast H n).2 (m-1) (m-1) at hr
  rw [← hrem,hd,← hr] at hR
  intro hD
  obtain ⟨x,hx⟩ := (intCriticalProduct_square_of_odd_square_disc s hs hD).map
    (Int.castRingHom (ZMod p))
  change ((intCriticalProduct n : ℤ):ZMod p)=x*x at hx
  rw [hR] at hx
  obtain ⟨k,hk⟩ := hdE
  have hh : c^(n-1)=c^k*c^k := by rw [hk,pow_add]
  rw [hh] at hx
  let d := c^k
  have hD0 : d≠0 := pow_ne_zero _ hc
  apply hw
  refine ⟨x/d,?_⟩
  field_simp [hD0]
  dsimp [d]
  linear_combination hx

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

set_option maxHeartbeats 1600000 in
theorem ramified_sixth_example :
    6*2^47≤4*(15480773:ℕ)^2 ∧ 4*(15480773:ℕ)^2<7*2^47 ∧
      ¬ IsSquare (Yamamura.truncatedLog (15480773^2)).discr := by
  refine ⟨by decide,by decide,?_⟩
  apply discr_nonsquare_of_reduced_band_residue (p:=11) (e:=13) <;> decide +kernel

end Yamamura.Research.OddSquareUnitCancellation
