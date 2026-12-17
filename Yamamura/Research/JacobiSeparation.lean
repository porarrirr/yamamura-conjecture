module

public import Yamamura.Research.JacobiInterval
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith

/-! # Removing every proper period of odd index from a Jacobi sign -/

@[expose] public section
namespace Yamamura.Research.JacobiSeparation

open Finset SignedEuclid

variable {K : Type*} [Field K] [CharP K 2]

def bit (K : Type*) [Field K] (s : ℤ) : K := if s = -1 then 1 else 0

def Short (d : ℕ) (f : ℕ → K) : Prop :=
  ∃ p t : ℕ, p.Prime ∧ Odd p ∧ d = p*t ∧ ∀ i, f (i+t) = f i

omit [Field K] [CharP K 2] in
theorem repeat_period {f : ℕ → K} {t : ℕ} (h : ∀ i, f (i+t) = f i)
    (i a : ℕ) : f (i+t*a) = f i := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ, ← add_assoc, h, ih]

private lemma maximal {d : ℕ} (hd : 0 < d) :
    ∃ c r : ℕ, d = c*r ∧ Odd r ∧ r ∣ c ∧
      ∀ p t : ℕ, p.Prime → Odd p → d = p*t → p ∣ r ∨ p.Coprime t := by
  classical
  let P := fun a : ℕ => Odd a ∧ a^2 ∣ d
  let r := Nat.findGreatest P d
  have hr : P r := Nat.findGreatest_spec hd (show P 1 by simp [P])
  have hrd : r ∣ d := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hr.2
  obtain ⟨c,hc⟩ := hrd
  refine ⟨c,r,hc.trans (mul_comm _ _),hr.1,?_,?_⟩
  · apply Nat.dvd_of_mul_dvd_mul_left hr.1.pos
    rw [← hc, ← pow_two]
    exact hr.2
  intro p t hp ho he
  by_cases h : p ∣ r
  · exact Or.inl h
  right
  apply hp.coprime_iff_not_dvd.mpr
  intro hpt
  have hpd : p^2 ∣ d := by rw [he, pow_two]; exact Nat.mul_dvd_mul_left _ hpt
  have hpr : (p*r)^2 ∣ d := by
    rw [mul_pow]
    exact (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd
      hpd hr.2
  have hle := Nat.le_of_dvd hd ((dvd_pow_self (p*r) (by decide : 2 ≠ 0)).trans hpr)
  have hmax : p*r ≤ r := Nat.le_findGreatest hle (show P (p*r) from ⟨ho.mul hr.1,hpr⟩)
  have := Nat.mul_lt_mul_of_pos_right hp.one_lt hr.1.pos
  omega

private lemma multiplier {p t : ℕ} (hp : p.Prime) (ho : Odd p) (ht : p.Coprime t) :
    ∃ u : ℕ, p ∣ 2*t*u+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hu : IsUnit ((↑(2*t : ℕ)) : ZMod p) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_two_right.mpr ho).mul_right ht).symm
  refine ⟨(-((↑(2*t : ℕ)) : ZMod p)⁻¹).val, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, mul_neg, ZMod.mul_inv_of_unit _ hu,
    Nat.cast_one, neg_add_cancel]

/-- Delete any summand missing a prime that occurs just once, preserving
all the other periods. The affine change multiplies the odd argument. -/
private theorem remove {d : ℕ} {s : Bool} (hd : Allowed d s) (r : ℕ)
    (hmax : ∀ p t : ℕ, p.Prime → Odd p → d = p*t → p ∣ r ∨ p.Coprime t)
    (S : Finset ℕ) (f : ℕ → ℕ → K)
    (h : ∀ a ∈ S, Short d (f a))
    (he : ∀ i, bit K (symbol d s i) = ∑ a ∈ S, f a i) :
    ∃ (T : Finset ℕ) (g : ℕ → ℕ → K),
      (∀ a ∈ T, ∃ p t : ℕ, p.Prime ∧ p ∣ r ∧ d = p*t ∧ ∀ i, g a (i+t) = g a i) ∧
      ∀ i, bit K (symbol d s i) = ∑ a ∈ T, g a i := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases good : ∀ a ∈ S, ∃ p t : ℕ, p.Prime ∧ p ∣ r ∧ d = p*t ∧ ∀ i, f a (i+t) = f a i
    · exact ⟨S,f,good,he⟩
    push Not at good
    obtain ⟨a,ha,bad⟩ := good
    obtain ⟨p,t,hp,ho,ht,htf⟩ := h a ha
    have hcop : p.Coprime t := (hmax p t hp ho ht).resolve_left fun hpr ↦ by
      obtain ⟨i,hi⟩ := bad p t hp hpr ht
      exact hi (htf i)
    obtain ⟨u,hu⟩ := multiplier hp ho hcop
    let L := fun i : ℕ => i+t*(u*(2*i+1))
    have hl (i : ℕ) : p ∣ 2*L i+1 := by
      rw [show 2*L i+1 = (2*t*u+1)*(2*i+1) by unfold L; ring]
      exact dvd_mul_of_dvd_left hu _
    let g := fun b i => f b i+f b (L i)
    refine ih (S.erase a) (erase_ssubset ha) g ?_ ?_
    · intro b hb
      obtain ⟨q,v,hq,hqo,hv,hbf⟩ := h b (mem_of_mem_erase hb)
      refine ⟨q,v,hq,hqo,hv,fun i ↦ ?_⟩
      dsimp only [g]
      rw [hbf, show L (i+v) = L i+v*(2*t*u+1) by unfold L; ring, repeat_period hbf]
    · intro i
      have hg : g a i = 0 := by
        unfold g L
        rw [repeat_period htf, CharTwo.add_self_eq_zero]
      rw [sum_erase_eq_sub ha, hg, sub_zero]
      simp only [g, sum_add_distrib, ← he, at_common hd hp.one_lt
        (show p ∣ d from ht ▸ dvd_mul_right _ _) (hl i)]
      simp [bit]


/- The geometric-sum argument adapts JacobiPulse in #976 (06ac913e).
Here only one period of the target is needed and either sign may be the background. -/

omit [CharP K 2] in
private theorem vanish {z : K} {r k : ℕ} (hz : IsPrimitiveRoot z r)
    (hk : 0 < k) (hlt : k < r) (f : ℕ → K)
    (hr : ∀ i, f (i+r) = f i) (hs : ∀ i, f (i+k) = f i) :
    ∑ i ∈ range r, z^i*f i = 0 := by
  let g := fun i => z^i*f i
  have e : (∑ i ∈ range k, g i) + (∑ i ∈ range r, g (k+i)) =
      (∑ i ∈ range r, g i) + (∑ i ∈ range k, g (r+i)) := by
    rw [← sum_range_add, ← sum_range_add, add_comm k r]
  have eg (i) : g (r+i) = g i := by
    simp only [g, add_comm r i, hr, pow_add, hz.pow_eq_one, mul_one]
  have ek (i) : g (k+i) = z^k*g i := by
    dsimp [g]
    rw [show f (k+i) = f i by rw [add_comm k, hs], pow_add, mul_assoc]
  simp only [eg, ek, ← mul_sum] at e
  rw [add_comm (∑ i ∈ range k, g i)] at e
  have ee := add_right_cancel e
  change (∑ i ∈ range r, g i) = 0
  exact (mul_eq_zero.mp (show (z^k-1)*(∑ i ∈ range r, g i) = 0 by
    rw [sub_mul, one_mul, ee, sub_self])).resolve_left
      (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hk.ne' hlt))

private theorem interval_coeff {z : K} {c r : ℕ} {s : Bool} (hz : IsPrimitiveRoot z r)
    (hd : Allowed (c*r) s) (h : r ∣ c) (hr : 3 ≤ r) (ho : Odd r) :
    ∑ i ∈ range r, z^i*bit K (symbol (c*r) s (c*i)) ≠ 0 := by
  let a := r/4+1
  let b := (3*r+3)/4
  let bg : K := if s then 0 else 1
  have he : (∑ i ∈ range r, z^i*bit K (symbol (c*r) s (c*i))) =
      ∑ i ∈ range r, z^i*((if r < 4*i ∧ 4*i < 3*r then 1 else 0)+bg) := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [interval hd h hr ho (mem_range.mp hi)]
    unfold bg bit
    split <;> cases s <;> simp [CharTwo.add_self_eq_zero]
  have hb : a < b := by unfold a b; omega
  have hf : (range r).filter (fun i => r < 4*i ∧ 4*i < 3*r) = Ico a b := by
    ext i; rw [mem_filter, mem_range, mem_Ico]; unfold a b; omega
  have hne : z ≠ 1 := hz.ne_one (by omega)
  rw [he]
  simp only [mul_add, sum_add_distrib, vanish hz (by decide : 0 < 1) (by omega) (fun _ ↦ bg)
    (fun _ ↦ rfl) (fun _ ↦ rfl), add_zero, mul_ite, mul_one, mul_zero, ← sum_filter, hf,
    geom_sum_Ico hne hb.le]
  apply div_ne_zero _ (sub_ne_zero.mpr hne)
  intro hzero
  apply hz.pow_ne_one_of_pos_of_lt (show b-a ≠ 0 by omega) (by unfold a b; omega)
  apply mul_left_cancel₀ (pow_ne_zero a (hz.ne_zero (by omega)))
  rw [← pow_add, Nat.add_sub_of_le hb.le, mul_one]
  exact sub_eq_zero.mp hzero

/-- No linear combination of arbitrary sequences of proper periods of odd
index reproduces the actual sign. This includes both parities of the
exponent in the corresponding Mersenne number. -/
theorem separation {d : ℕ} {s : Bool} (hd : Allowed d s)
    (S : Finset ℕ) (f : ℕ → ℕ → AlgebraicClosure (ZMod 2))
    (hs : ∀ a ∈ S, Short d (f a)) :
    ¬∀ i, bit _ (symbol d s i) = ∑ a ∈ S, f a i := by
  intro he
  obtain ⟨c,r,hcr,ho,h,hm⟩ := maximal (show 0 < d by have := hd.1; omega)
  obtain ⟨T,g,hg,eg⟩ := remove hd r hm S f hs he
  have hro := Nat.odd_iff.mp ho
  by_cases h1 : r = 1
  · have ht : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨p,_,hp,hpr,_⟩ := hg a ha
      exact hp.not_dvd_one (h1 ▸ hpr)
    obtain ⟨i,hi⟩ := some_negative hd
    have := eg i
    simp [ht,hi,bit] at this
  subst d
  have hr : 3 ≤ r := by omega
  have : NeZero (r : ZMod 2) := ⟨fun hz ↦ by
    have := (ZMod.natCast_eq_zero_iff r 2).mp hz
    omega⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod 2)) r
  apply interval_coeff hz hd h hr ho
  simp only [eg, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a ha
  obtain ⟨p,t,hp,hpr,hpt,hg'⟩ := hg a ha
  obtain ⟨k,hk⟩ := hpr
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < p*k from hk ▸ ho.pos)
  have hkt : c*k = t := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← hpt, hk]; ring
  have hl : k < r := by
    have := Nat.mul_lt_mul_of_pos_right hp.one_lt hk0
    omega
  apply vanish hz hk0 hl (fun i ↦ g a (c*i))
  · intro i
    rw [mul_add, hpt, mul_comm p t, repeat_period hg']
  intro i
  rw [mul_add,hkt,hg']

end Yamamura.Research.JacobiSeparation
