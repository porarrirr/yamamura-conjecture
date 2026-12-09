module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset

namespace Yamamura.Research.RootScaleHarmonicReflection

def harmonicResidue (p m : ℕ) : ZMod p :=
  ∑ i ∈ range m, ((i+1 : ℕ) : ZMod p)⁻¹

private theorem reverse_sum_range {A : Type*} [AddCommMonoid A] (m : ℕ) (f : ℕ → A) :
    (∑ j ∈ range m, f (m-1-j)) = ∑ j ∈ range m, f j := by
  apply sum_bij (fun j _ => m-1-j)
  · intro j hj
    have h := mem_range.mp hj
    exact mem_range.mpr (by omega)
  · intro i hi j hj he
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    omega
  · intro j hj
    have h := mem_range.mp hj
    exact ⟨m-1-j, mem_range.mpr (by omega), by omega⟩
  · simp

variable {p : ℕ} [Fact p.Prime]

/-- The omitted high denominators reflect to the negatives of the
small denominators, with no root splitting hypothesis. -/
theorem harmonicResidue_reflection_split (s : ℕ) (hs : 1≤s) (hsp : s≤p) :
    harmonicResidue p (p-1) = harmonicResidue p (p-s) - harmonicResidue p (s-1) := by
  have h : p-1=(p-s)+(s-1) := by omega
  unfold harmonicResidue
  rw [h,sum_range_add,sub_eq_add_neg]
  congr 1
  calc
    _ = ∑ j ∈ range (s-1), -(((s-2-j+1 : ℕ) : ZMod p)⁻¹) := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      have he : (p-s+j+1)+(s-2-j+1)=p := by omega
      have hh : ((p-s+j+1 : ℕ):ZMod p)+((s-2-j+1 : ℕ):ZMod p)=0 := by
        rw [← Nat.cast_add,he,CharP.cast_eq_zero (R := ZMod p) p]
      rw [eq_neg_of_add_eq_zero_left hh,inv_neg]
    _ = _ := by
      rw [sum_neg_distrib]
      congr 1
      have he : s-1-1=s-2 := by omega
      simpa only [he] using (reverse_sum_range (s-1) (fun j => ((j+1 : ℕ) : ZMod p)⁻¹))

theorem full_harmonicResidue_zero (hp : 3≤p) :
    harmonicResidue p (p-1)=0 := by
  have hp' : p.Prime := Fact.out
  have he := harmonicResidue_reflection_split p hp'.pos le_rfl
  have hzero : harmonicResidue p 0=0 := by simp [harmonicResidue]
  rw [Nat.sub_self,hzero,zero_sub] at he
  have ht : (2 : ZMod p)*harmonicResidue p (p-1)=0 := by linear_combination he
  have h2 : (2 : ZMod p)≠0 := by
    change ((2 : ℕ):ZMod p)≠0
    rw [ne_eq,CharP.cast_eq_zero_iff (ZMod p) p]
    intro hh
    have := Nat.le_of_dvd (by decide : 0<2) hh
    omega
  exact (mul_eq_zero.mp ht).resolve_left h2

theorem harmonicResidue_reflection (hp : 3≤p) (s : ℕ) (hs : 1≤s) (hsp : s≤p) :
    harmonicResidue p (p-s)=harmonicResidue p (s-1) := by
  have h := harmonicResidue_reflection_split s hs hsp
  rw [full_harmonicResidue_zero hp] at h
  exact sub_eq_zero.mp h.symm

omit [Fact p.Prime] in
theorem floor_sq_near (q : ℕ) (hpq : q<p) (hqp : p<2*q) (hd : (p-q)^2<p) :
    q^2/p = p-2*(p-q) := by
  let d := p-q
  let c := p-2*d
  have hp : 0<p := by omega
  have hq : q=d+c := by dsimp [d,c]; omega
  have hh : p=2*d+c := by dsimp [d,c]; omega
  have he : q^2=p*c+d^2 := by rw [hq,hh]; ring
  change q^2/p=c
  rw [he,Nat.mul_add_div hp,Nat.div_eq_of_lt hd,add_zero]

/-- In a sufficiently short external-prime window, the identity
evaluation of the large band is a harmonic sum of size 2(p−q)−1.
This does not determine the resultant character. -/
theorem near_prime_identity (q : ℕ) (hp : 3≤p) (hpq : q<p) (hqp : p<2*q)
    (hd : (p-q)^2<p) :
    harmonicResidue p (q^2/p)=harmonicResidue p (2*(p-q)-1) := by
  rw [floor_sq_near q hpq hqp hd]
  exact harmonicResidue_reflection hp _ (by omega) (by omega)


section Field
variable {K : Type*} [Field K] [CharP K p]

/-- Evaluate the ordinary harmonic truncation over a possibly nonsplit
characteristic-p field. -/
def harmonicValue (m : ℕ) (x : K) : K :=
  ∑ j ∈ range m, x^(j+1) * (((j+1 : ℕ) : K)⁻¹)

omit [Fact p.Prime] in
/-- Reflect the omitted high denominators. This is an evaluation
identity in any field of characteristic p, not just at rational roots. -/
theorem harmonicValue_tail (s : ℕ) (hs : 1≤s) (hsp : s≤p)
    (x : K) (hx : x≠0) :
    harmonicValue (p-1) x =
      harmonicValue (p-s) x - x^p * harmonicValue (s-1) x⁻¹ := by
  have h : p-1=(p-s)+(s-1) := by omega
  unfold harmonicValue
  rw [h,sum_range_add,sub_eq_add_neg]
  congr 1
  calc
    _ = ∑ j ∈ range (s-1),
        (-x^p) * ((x⁻¹)^(s-2-j+1) * (((s-2-j+1 : ℕ) : K)⁻¹)) := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      let a := p-s+j+1
      let b := s-2-j+1
      have he : a+b=p := by dsimp [a,b]; omega
      have hc : (a:K)+(b:K)=0 := by
        rw [← Nat.cast_add,he,CharP.cast_eq_zero K p]
      have hm : x^p*(x⁻¹)^b=x^a := by
        rw [← he,pow_add,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hx),mul_one]
      change x^a*(a:K)⁻¹ = (-x^p)*((x⁻¹)^b*(b:K)⁻¹)
      rw [eq_neg_of_add_eq_zero_left hc,inv_neg,mul_neg,neg_mul,← mul_assoc,hm]
    _ = _ := by
      rw [← mul_sum,neg_mul]
      congr 2
      have hh : s-1-1=s-2 := by omega
      simpa only [hh] using
        (reverse_sum_range (s-1) (fun j => (x⁻¹)^(j+1) * (((j+1 : ℕ) : K)⁻¹)))

/-- Cancellation of the full finite logarithm leaves a short relation
between the two reciprocal evaluations of the truncated harmonic sum. -/
theorem harmonicValue_paired (s : ℕ) (hs : 1≤s) (hsp : s≤p)
    (x : K) (hx : x≠0) :
    harmonicValue (p-s) x + x^p*harmonicValue (p-s) x⁻¹ =
      harmonicValue (s-1) x + x^p*harmonicValue (s-1) x⁻¹ := by
  have h1 := harmonicValue_tail s hs hsp x hx
  have h2 := harmonicValue_tail s hs hsp x⁻¹ (inv_ne_zero hx)
  rw [inv_inv,inv_pow] at h2
  have h3 := harmonicValue_tail p ((Fact.out : p.Prime).pos) le_rfl x hx
  rw [Nat.sub_self,show harmonicValue 0 x = 0 by simp [harmonicValue],zero_sub] at h3
  calc
    _ = harmonicValue (p-1) x + x^p*harmonicValue (p-1) x⁻¹ +
        (harmonicValue (s-1) x + x^p*harmonicValue (s-1) x⁻¹) := by
      rw [h1,h2]
      have hh : x^p * (x^p)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hx)
      linear_combination harmonicValue (s-1) x * hh
    _ = _ := by rw [h3,neg_add_cancel,zero_add]

/-- At a lower cyclotomic root the multiplier is only x^(p−q). For
p=q+d with d²<p the right side uses just denominators up to 2d−1.
This constrains a reciprocal pair, not its quadratic character. -/
theorem near_prime_lower_pair {q : ℕ} (hpq : q<p) (hqp : p<2*q) (hd : (p-q)^2<p)
    (x : K) (hx : x≠0) (hxq : x^q=1) :
    let d := p-q
    let m := q^2/p
    harmonicValue m x + x^d * harmonicValue m x⁻¹ =
      harmonicValue (2*d-1) x + x^d * harmonicValue (2*d-1) x⁻¹ := by
  have hp : p=q+(p-q) := by omega
  have he : x^p=x^(p-q) := by
    calc
      _ = x^(q+(p-q)) := congrArg (fun n : ℕ => x^n) hp
      _ = _ := by rw [pow_add,hxq,one_mul]
  dsimp only
  rw [floor_sq_near q hpq hqp hd,← he]
  exact harmonicValue_paired (2*(p-q)) (by omega) (by omega) x hx

end Field

end Yamamura.Research.RootScaleHarmonicReflection
