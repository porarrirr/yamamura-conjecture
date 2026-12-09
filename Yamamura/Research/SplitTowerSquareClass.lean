module

public import Yamamura.Research.SplitTowerUnitPrecision
import all Yamamura.Research.SplitTowerUnitPrecision
import all Yamamura.Research.SplitTowerDiscriminant
import all Yamamura.Research.RamifiedSplitPadic

public noncomputable section

open Polynomial Finset
open scoped NNReal Classical

namespace Yamamura.Research.SplitTowerSquareClass

open P37SplitSeed SplitTowerOrbit SplitTowerUnitPrecision SplitTowerDiscriminant
open SplitTowerScalar RamifiedSplitPadic

variable {p : ℕ} [Fact p.Prime]

private theorem padic_close_quotient_square (hp3 : 3≤p) (a b : ℚ_[p])
    (hc : ‖a-b‖ < ‖b‖) : IsSquare (a/b) := by
  have hb : b ≠ 0 := by
    intro h
    rw [h,sub_zero,norm_zero] at hc
    exact (not_lt_of_ge (norm_nonneg a)) hc
  have hn : ‖a/b-1‖ < 1 := by
    rw [div_sub_one hb,norm_div,div_lt_one₀ (norm_pos_iff.mpr hb)]
    exact hc
  have hnorm : ‖a/b‖ ≤ 1 := by
    have h : ‖a/b‖ ≤ max ‖a/b-1‖ ‖(1 : ℚ_[p])‖ := by
      convert Padic.nonarchimedean (a/b-1) 1 using 1; ring_nf
    exact h.trans (max_le (le_of_lt hn) (by simp))
  let u : ℤ_[p] := ⟨a/b,hnorm⟩
  let F : ℤ_[p][X] := X^2-C u
  have h0 : F.aeval (1 : ℤ_[p]) = 1-u := by simp [F]
  have hd : F.derivative.aeval (1 : ℤ_[p]) = 2 := by norm_num [F]
  have hn2 : ‖(2 : ℤ_[p])‖=1 := by
    apply PadicInt.isUnit_iff.mp
    apply isUnit_of_red_ne_zero
    change PadicInt.toZMod ((2 : ℕ) : ℤ_[p]) ≠ 0
    rw [map_natCast]
    exact (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr
      (fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega)
  have hH : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖^2 := by
    rw [hd,hn2,one_pow,h0,norm_sub_rev,← PadicInt.norm_coe]
    exact hn
  obtain ⟨z,hz,_,_⟩ := hensels_lemma hH
  have he : z^2=u := by simpa [F,sub_eq_zero] using hz
  refine ⟨(z : ℚ_[p]),?_⟩
  exact (congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) he).symm.trans (by
    push_cast
    rw [pow_two])

variable {m : ℕ} (S : Seed p m)

private theorem criticalResultant_reference_close (hp3 : 3≤p) (r : ℕ) (hr : 2≤r) :
    ‖(criticalResultant p m r : ℚ_[p]) - (harmonicReference S r : ℚ_[p])‖ <
      ‖(harmonicReference S r : ℚ_[p])‖ := by
  let E := PadicAlgCl p
  let b : ℚ_[p] := (harmonicReference S r : ℚ_[p])
  let a : ℚ_[p] := (criticalResultant p m r : ℚ_[p])
  have he : (criticalResultant p m r : E) = (a : E) := by
    change Rat.castHom E _ = ((algebraMap ℚ_[p] E).comp (Rat.castHom ℚ_[p])) _
    congr 1
  have h := criticalResultant_precision S hp3 r hr
  dsimp only at h
  rw [he] at h
  change (Valued.v : Valuation E ℝ≥0) ((a : E)-(b : E)) <
    (Valued.v : Valuation E ℝ≥0) (b : E) at h
  rw [← map_sub (algebraMap ℚ_[p] E)] at h
  have h' := (NNReal.coe_lt_coe).mpr h
  rw [PadicAlgCl.valuation_coe,PadicAlgCl.valuation_coe,
    PadicAlgCl.norm_extends,PadicAlgCl.norm_extends] at h'
  exact h'

theorem criticalResultant_eq_square_mul_reference (hp3 : 3≤p) (r : ℕ) (hr : 2≤r) :
    ∃ x : ℚ_[p], x ≠ 0 ∧
      (criticalResultant p m r : ℚ_[p]) = x*x*(harmonicReference S r : ℚ_[p]) := by
  have h := criticalResultant_reference_close S hp3 r hr
  let a : ℚ_[p] := (criticalResultant p m r : ℚ_[p])
  let b : ℚ_[p] := (harmonicReference S r : ℚ_[p])
  obtain ⟨x,hx⟩ := padic_close_quotient_square hp3 a b h
  have hb : b ≠ 0 := by
    intro hh
    change ‖a-b‖ < ‖b‖ at h
    rw [hh,sub_zero,norm_zero] at h
    exact (not_lt_of_ge (norm_nonneg a)) h
  have ha : a ≠ 0 := by intro hh; simp [a,hh] at h
  refine ⟨x, ?_, (div_eq_iff hb).mp hx⟩
  intro hz
  exact ha (div_eq_zero_iff.mp (by simpa [hz] using hx) |>.resolve_right hb)

private theorem sign_disappears (N : ℕ) (hN : N%4=1) :
    ((-1 : ℚ)^((N-1)*N))=1 ∧ ((-1 : ℚ)^(N*(N-1)/2))=1 := by
  have h : N-1=4*(N/4) := by omega
  constructor
  · rw [h,show 4*(N/4)*N=2*(2*(N/4)*N) by ring,pow_mul]
    norm_num
  · have e : N*(N-1)/2=2*(N*(N/4)) := by
      rw [h,show N*(4*(N/4))=(2*(N*(N/4)))*2 by ring]
      simp
    rw [e,pow_mul]
    norm_num

theorem discriminant_eq_reference_mul_of_degree (r : ℕ) (hN : 2≤m*p^r) (hm0 : 0<m) (hn : (m*p^r)%4=1) :
    let N := m*p^r
    (Yamamura.truncatedLog N).discr =
      (m : ℚ) * (p : ℚ)^(-((r*(N-2) : ℕ) : ℤ)) * criticalResultant p m r := by
  dsimp only
  let N := m*p^r
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  obtain ⟨hs,ht⟩ := sign_disappears N hn
  rw [show criticalResultant p m r =
      ((p : ℚ)^r)^(N-1)*((N : ℚ)⁻¹*(Yamamura.truncatedLog N).discr) by
    have hh := resultant_formula_of_degree r hN
    change criticalResultant p m r = ((p : ℚ)^r)^(N-1) *
      ((-1 : ℚ)^((N-1)*N) * ((-1 : ℚ)^(N*(N-1)/2) *
        ((N : ℚ)⁻¹ * (Yamamura.truncatedLog N).discr))) at hh
    simpa only [hs,ht,one_mul] using hh]
  have hd : (r*(N-1):ℕ)=r*(N-2)+r := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  rw [← pow_mul,hd,pow_add,zpow_neg,zpow_natCast]
  have he : (N : ℚ) = (m : ℚ)*(p : ℚ)^r := by simp [N,Nat.cast_pow]
  rw [he]
  field_simp
  change (Yamamura.truncatedLog N).discr * _ = _
  ring


include S in
theorem discriminant_eq_reference_mul (r : ℕ) (hr : 2≤r) (hn : (m*p^r)%4=1) :
    let N := m*p^r
    (Yamamura.truncatedLog N).discr =
      (m : ℚ) * (p : ℚ)^(-((r*(N-2) : ℕ) : ℤ)) * criticalResultant p m r :=
  discriminant_eq_reference_mul_of_degree r (degree_ge_two S r hr) S.positive hn

/-- The actual discriminant's local square class is represented by
the prime-to-p harmonic product times the explicit degree scalar. -/
theorem discriminant_squareClass_split_shallow (hp3 : 3≤p) (r : ℕ) (hr : 2≤r)
    (hn : (m*p^r)%4=1) :
    let N := m*p^r
    ∃ y : ℚ_[p], y ≠ 0 ∧
      (((Yamamura.truncatedLog N).discr : ℚ) : ℚ_[p]) =
        y*y*((m : ℚ_[p]) * (p : ℚ_[p])^(-((r*(N-2) : ℕ):ℤ)) *
          (nonidentityHarmonic S : ℚ_[p])) := by
  dsimp only
  let q : ℕ := p^r
  let N : ℕ := m*q
  let H : ℚ_[p] := harmonicSeed m (S.root S.identity)
  let U : ℚ_[p] := nonidentityHarmonic S
  let A : ℚ_[p] := (m : ℚ_[p]) * (p : ℚ_[p])^(-((r*(N-2) : ℕ):ℤ))
  let R : ℚ_[p] := (criticalResultant p m r : ℚ_[p])
  let Δ : ℚ_[p] := (((Yamamura.truncatedLog N).discr : ℚ) : ℚ_[p])
  have hΔ : Δ = A*R := by
    have h := congrArg (Rat.castHom ℚ_[p]) (discriminant_eq_reference_mul S r hr hn)
    simpa only [map_mul,map_zpow₀,map_natCast,Rat.coe_castHom] using h
  obtain ⟨x,hx,hR⟩ := criticalResultant_eq_square_mul_reference S hp3 r hr
  change R=x*x*(harmonicReference S r : ℚ_[p]) at hR
  have hB : (harmonicReference S r : ℚ_[p]) = H^(q-1)*U^q := by
    simp only [harmonicReference,PadicInt.coe_mul,PadicInt.coe_pow]
    rfl
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨k,hq⟩ := hpodd.pow (n := r)
  change q=2*k+1 at hq
  have hq' : q-1=2*k := by omega
  let y := x*H^k*U^k
  have he : Δ=y*y*(A*U) := by
    rw [hΔ,hR,hB,hq',hq,pow_add,pow_mul,pow_mul,pow_one]
    unfold y
    ring
  have hnz : Δ ≠ 0 := by
    intro hz
    have hd : (Yamamura.truncatedLog N).discr=0 := by
      change (((Yamamura.truncatedLog N).discr : ℚ) : ℚ_[p])=0 at hz
      exact_mod_cast hz
    have hv := discriminant_valuation S hp3 r hr
    dsimp only at hv
    change (Valued.v : Valuation (PadicAlgCl p) _) ((Yamamura.truncatedLog N).discr : PadicAlgCl p) = _ at hv
    rw [hd,Rat.cast_zero,map_zero] at hv
    have hpv : (Valued.v : Valuation (PadicAlgCl p) _) (p : PadicAlgCl p) ≠ 0 := by
      exact fun h => (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : PadicAlgCl p)≠0)
        ((Valuation.zero_iff _).mp h)
    exact (zpow_ne_zero _ hpv) hv.symm
  refine ⟨y,?_, he⟩
  intro h
  exact hnz (by rw [he,h,zero_mul,zero_mul])

end Yamamura.Research.SplitTowerSquareClass
