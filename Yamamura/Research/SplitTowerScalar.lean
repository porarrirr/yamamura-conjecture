module

public import Yamamura.Research.P37SplitSeed
public import Yamamura.Research.RamifiedSplitPadic
public import Yamamura.Research.RamifiedActualLayerPartition
import all Yamamura.Target
import all Yamamura.Research.RamifiedSplitPadic
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial Finset
open scoped NNReal

namespace Yamamura.Research.SplitTowerScalar

open P37SplitSeed RamifiedActualDifference RamifiedSplitPadic
open RamifiedActualLayerPartition RamifiedLayerIndex

private def fieldH {E : Type*} [Field E] (N : ℕ) (w : E) : E :=
  ∑ j ∈ range (N+1), w^j/(j : E)

private def fieldUnits {E : Type*} [Field E] (p N : ℕ) (w : E) : E :=
  ∑ j ∈ (range (N+1)).filter (fun j => ¬p ∣ j), w^j/(j : E)

private theorem fieldH_split {E : Type*} [Field E] {p : ℕ} (hp : 0<p) (M : ℕ) (w : E) :
    fieldH (p*M) w = fieldUnits p (p*M) w + (p : E)⁻¹*fieldH M (w^p) := by
  rw [fieldH,fieldUnits,fieldH,mul_sum,
    ← sum_filter_add_sum_filter_not (range (p*M+1)) (fun j => p ∣ j),add_comm]
  congr 1
  rw [sum_multiples hp M]
  refine sum_congr rfl fun j hj => ?_
  simp only [Nat.cast_mul, ← pow_mul, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem target_eval {E : Type*} [Field E] [CharZero E] (N : ℕ) (w : E) :
    ((Yamamura.truncatedLog N).map (Rat.castHom E)).eval w = 1+fieldH N w := by
  unfold Yamamura.truncatedLog fieldH
  rw [sum_range_succ']
  simp only [Polynomial.map_add,Polynomial.map_one,Polynomial.map_sum,
    Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,eval_add,eval_one,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,map_div₀,map_one,map_natCast,
    pow_zero,Nat.cast_zero,div_zero,add_zero]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [one_div,div_eq_mul_inv,mul_comm]

variable {p : ℕ} [Fact p.Prime]

/-- The harmonic seed evaluated with unit denominators in the p-adic integers. -/
@[expose] def harmonicSeed (m : ℕ) (w : ℤ_[p]) : ℤ_[p] :=
  ∑ j ∈ range m, w^(j+1)*((j+1 : ℕ) : ℤ_[p]).inv

private def unitH (N : ℕ) (w : ℤ_[p]) : ℤ_[p] :=
  ∑ j ∈ (range (N+1)).filter (fun j => ¬p ∣ j), w^j*(j : ℤ_[p]).inv

private theorem map_inv_unit {j : ℕ} (hj : ¬p ∣ j) :
    intToAlgCl p (j : ℤ_[p]).inv = (j : PadicAlgCl p)⁻¹ := by
  have h := congrArg (intToAlgCl p) (padic_nat_mul_inv hj)
  simp only [map_mul,map_natCast,map_one] at h
  exact eq_inv_of_mul_eq_one_right h

private theorem map_unitH (N : ℕ) (w : ℤ_[p]) :
    intToAlgCl p (unitH N w) = fieldUnits p N (intToAlgCl p w) := by
  rw [unitH,fieldUnits,map_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [map_mul,map_pow,map_inv_unit (mem_filter.mp hj).2,div_eq_mul_inv]

private theorem map_seed {m : ℕ} (hm : m<p) (w : ℤ_[p]) :
    intToAlgCl p (harmonicSeed m w) = fieldH m (intToAlgCl p w) := by
  rw [harmonicSeed,map_sum,fieldH]
  conv_rhs => rw [sum_range_succ']
  have hz : (intToAlgCl p w)^0 / ((0 : ℕ) : PadicAlgCl p) = 0 := by simp
  rw [hz,add_zero]
  refine sum_congr rfl fun j hj => ?_
  have hd : ¬p ∣ j+1 := by
    intro h
    have := Nat.le_of_dvd (Nat.succ_pos j) h
    have := mem_range.mp hj
    omega
  rw [map_mul,map_pow,map_inv_unit hd,div_eq_mul_inv]

def scalar (m r : ℕ) (w : ℤ_[p]) : ℤ_[p] :=
  (p : ℤ_[p])^r + harmonicSeed m w +
    ∑ a ∈ range r, (p : ℤ_[p])^(a+1)*unitH (m*p^(a+1)) w

private theorem map_harmonic {m : ℕ} (hm : m<p) (r : ℕ) (w : ℤ_[p]) (hw : w^p=w) :
    (p : PadicAlgCl p)^r*fieldH (m*p^r) (intToAlgCl p w) =
      intToAlgCl p (harmonicSeed m w + ∑ a ∈ range r, (p : ℤ_[p])^(a+1)*unitH (m*p^(a+1)) w) := by
  have hwp : (intToAlgCl p w)^p = intToAlgCl p w := by rw [← map_pow,hw]
  have hp : p.Prime := Fact.out
  induction r with
  | zero => simp [map_seed hm]
  | succ r ih =>
    have hdeg : m*p^(r+1)=p*(m*p^r) := by rw [pow_succ]; ring
    have hn : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hscale : (p : PadicAlgCl p)^(r+1)*(p : PadicAlgCl p)⁻¹ = (p : PadicAlgCl p)^r := by
      rw [pow_succ,mul_assoc,mul_inv_cancel₀ hn,mul_one]
    have hstep (z : PadicAlgCl p) : (p : PadicAlgCl p)^(r+1)*
        ((p : PadicAlgCl p)⁻¹*z) = (p : PadicAlgCl p)^r*z := by rw [← mul_assoc,hscale]
    rw [hdeg,fieldH_split hp.pos,hwp,mul_add,hstep,ih,sum_range_succ,← hdeg]
    simp [map_unitH]
    ring

theorem actual_scalar {m : ℕ} (hm : m<p) (r : ℕ) (w : ℤ_[p]) (hw : w^p=w) :
    normalizedTargetValue p r (m*p^r) (intToAlgCl p w) = intToAlgCl p (scalar m r w) := by
  rw [normalizedTargetValue,target_eval,mul_add,mul_one,map_harmonic hm _ _ hw]
  simp [scalar]
  ring

private theorem unitH_red (w : ℤ_[p]) (N : ℕ) :
    PadicInt.toZMod (unitH N w) =
      ∑ j ∈ (range (N+1)).filter (fun j => ¬p ∣ j), (PadicInt.toZMod w)^j/(j : ZMod p) := by
  rw [unitH,map_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := congrArg (PadicInt.toZMod (p := p)) (padic_nat_mul_inv (mem_filter.mp hj).2)
  simp only [map_mul,map_natCast,map_one] at h
  rw [map_mul,map_pow,eq_inv_of_mul_eq_one_right h,div_eq_mul_inv]

private theorem unitH_first_red (m : ℕ) (w : ℤ_[p]) (hm : w^m=1)
    (hw : PadicInt.toZMod w ≠ 1) : PadicInt.toZMod (unitH (m*p) w) = 0 := by
  rw [unitH_red]
  have hp : p.Prime := Fact.out
  have hlast : ((range (m*p+1)).filter (fun i => ¬p ∣ i)) =
      (range (p*m)).filter (fun i => ¬p ∣ i) := by
    have hpM : p ∣ m*p := dvd_mul_left p m
    rw [← Nat.mul_comm m p] -- use the equal upper bounds
    ext j
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨h,hn⟩
      have hne : j ≠ m*p := fun he => hn (he.symm ▸ hpM)
      exact ⟨by omega,hn⟩
    · rintro ⟨h,hn⟩
      exact ⟨by omega,hn⟩
  rw [hlast,sum_unit_blocks hp.pos (dvd_refl p) m]
  have hgeom : ∑ j ∈ range m,(PadicInt.toZMod w)^j = 0 := by
    have h := geom_sum_mul (PadicInt.toZMod w) m
    rw [← map_pow,hm,map_one,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hw)
  apply sum_eq_zero
  intro b hb
  calc
    _ = ((PadicInt.toZMod w)^b/(b : ZMod p)) *
        ∑ j ∈ range m, (PadicInt.toZMod w)^j := by
          rw [mul_sum]
          refine sum_congr rfl fun j hj => ?_
          simp only [pow_add,pow_mul,ZMod.pow_card,Nat.cast_add,Nat.cast_mul,
            CharP.cast_eq_zero (R := ZMod p) p,zero_mul,add_zero,div_eq_mul_inv]
          ring
    _ = 0 := by rw [hgeom,mul_zero]

/-- For every split nonidentity seed root the normalized actual scalar
has exactly the seed residue at precision p², uniformly in r≥2. -/
theorem scalar_redPow (m r : ℕ) (hr : 2≤r) (w : ℤ_[p]) (hm : w^m=1)
    (hw : PadicInt.toZMod w ≠ 1) :
    PadicInt.toZModPow 2 (scalar m r w) = PadicInt.toZModPow 2 (harmonicSeed m w) := by
  have hd_const : ((p : ℤ_[p])^2) ∣ (p : ℤ_[p])^r := pow_dvd_pow _ hr
  have hsum : ((p : ℤ_[p])^2) ∣
      ∑ a ∈ range r, (p : ℤ_[p])^(a+1)*unitH (m*p^(a+1)) w := by
    apply dvd_sum
    intro a ha
    cases a with
    | zero =>
      simp only [Nat.zero_add,pow_one]
      obtain ⟨z,hz⟩ := (red_zero_iff_dvd _).1 (unitH_first_red m w hm hw)
      refine ⟨z,?_⟩
      rw [hz,pow_two,mul_assoc]
    | succ a =>
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 2≤a.succ+1)) _
  rw [scalar,map_add,map_add,(redPow_zero_iff_dvd 2 _).2 hd_const,
    (redPow_zero_iff_dvd 2 _).2 hsum,zero_add,add_zero]

/-- Reduction modulo p does not need the nonidentity hypothesis. -/
theorem scalar_red (m r : ℕ) (hr : 1≤r) (w : ℤ_[p]) :
    PadicInt.toZMod (scalar m r w) = PadicInt.toZMod (harmonicSeed m w) := by
  have hpz : PadicInt.toZMod ((p : ℕ):ℤ_[p]) = (0:ZMod p) := by
    rw [map_natCast,CharP.cast_eq_zero (R := ZMod p) p]
  rw [scalar,map_add,map_add,map_pow,hpz,zero_pow (by omega : r≠0),zero_add]
  have hzero : PadicInt.toZMod (∑ a ∈ range r, (p : ℤ_[p])^(a+1)*unitH (m*p^(a+1)) w)=0 := by
    rw [map_sum]
    apply sum_eq_zero
    intro a ha
    rw [map_mul,map_pow,hpz,zero_pow (by omega : a+1≠0),zero_mul]
  rw [hzero,add_zero]


/-- The Frobenius power fixes any split prime-to-p root. -/
theorem split_root_pow {m : ℕ} (hp : m∣p-1) {w : ℤ_[p]} (hw : w^m=1) :
    w^p=w := by
  obtain ⟨k,hk⟩ := hp
  have hpos : 0<p := (Fact.out : p.Prime).pos
  have he : p=m*k+1 := by omega
  calc
    w^p = w^(m*k+1) := congrArg (fun d : ℕ => w^d) he
    _ = w := by rw [pow_succ,pow_mul,hw,one_pow,one_mul]

local notation "v" => (Valued.v : Valuation (PadicAlgCl p) ℝ≥0)

private theorem vint_unit {a : ℤ_[p]} (ha : IsUnit a) : v (intToAlgCl p a) = 1 := by
  apply NNReal.eq
  rw [PadicAlgCl.valuation_coe]
  have h : ‖((a : ℚ_[p]) : PadicAlgCl p)‖ = 1 := by
    rw [PadicAlgCl.norm_extends,PadicInt.norm_coe]
    exact PadicInt.isUnit_iff.mp ha
  change ‖(intToAlgCl p) a‖ = _
  exact h

private theorem vint_simple {a : ℤ_[p]} (ha : PadicInt.toZMod a = 0)
    (ha2 : PadicInt.toZModPow 2 a ≠ 0) :
    v (intToAlgCl p a) = v (p : PadicAlgCl p) := by
  obtain ⟨b,hb⟩ := (red_zero_iff_dvd a).mp ha
  have hbu : PadicInt.toZMod b ≠ 0 := by
    intro hz
    obtain ⟨c,hc⟩ := (red_zero_iff_dvd b).mp hz
    apply ha2
    apply (redPow_zero_iff_dvd 2 a).mpr
    exact ⟨c,by rw [hb,hc,pow_two,mul_assoc]⟩
  rw [hb,map_mul,Valuation.map_mul,vint_unit (isUnit_of_red_ne_zero hbu),mul_one,map_natCast]

/-- Uniform seed-to-scalar transfer for the actual truncated logarithm.
In valuation-one cases the mod-p² test is required, not just a zero
leading residue. -/
theorem actual_scalar_valuation {m r : ℕ} (hm : m<p) (hsplit : m∣p-1)
    (hr : 2≤r) (w : ℤ_[p]) (hw : w^m=1) (hred : PadicInt.toZMod w≠1)
    (hshallow : PadicInt.toZModPow 2 (harmonicSeed m w)≠0) :
    v (normalizedTargetValue p r (m*p^r) (intToAlgCl p w)) =
      if PadicInt.toZMod (harmonicSeed m w)=0 then v (p : PadicAlgCl p) else 1 := by
  rw [actual_scalar hm r w (split_root_pow hsplit hw)]
  have he := scalar_red m r (by omega) w
  by_cases hz : PadicInt.toZMod (harmonicSeed m w)=0
  · rw [ite_eq_left hz]
    apply vint_simple (he.trans hz)
    rw [scalar_redPow m r hr w hw hred]
    exact hshallow
  · rw [ite_eq_right hz]
    apply vint_unit
    apply isUnit_of_red_ne_zero
    rw [he]
    exact hz

end Yamamura.Research.SplitTowerScalar

