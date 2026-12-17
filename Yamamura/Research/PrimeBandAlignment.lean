module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Aligning one power from each of finitely many infinite sets of primes

Only ratios of two distinct prime logarithms need to be irrational.
No independence hypothesis on the reciprocals of three or more logs is used.
-/

@[expose] public section
noncomputable section
namespace Yamamura.Research.PrimeBandAlignment
open Real

private abbrev L (p : ℕ) := Real.log p

private lemma pos {p : ℕ} (hp : p.Prime) : 0 < L p :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

private lemma irrat {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Irrational (L p / L q) := by
  rintro ⟨a,ha⟩
  have ha' : 0 < (a:ℝ) := ha.symm ▸ div_pos (pos hp) (pos hq)
  have hn : 0 < a.num := Rat.num_pos.mpr (by exact_mod_cast ha')
  have hd := a.den_pos
  rw [Rat.cast_def, div_eq_div_iff (by positivity) (pos hq).ne'] at ha
  have he : (p:ℝ)^a.den = (q:ℝ)^a.num.toNat := by
    have := hp.pos
    have := hq.pos
    apply Real.log_injOn_pos (by show 0 < _; positivity) (by show 0 < _; positivity)
    rw [Real.log_pow,Real.log_pow, ← Int.cast_natCast (R := ℝ) a.num.toNat, Int.toNat_of_nonneg hn.le]
    unfold L at ha
    linarith
  have he' : p^a.den = q^a.num.toNat := by exact_mod_cast he
  apply hne
  apply (Nat.prime_dvd_prime_iff_eq hp hq).mp
  apply hp.dvd_of_dvd_pow (n := a.num.toNat)
  rw [← he']
  exact dvd_pow_self _ hd.ne'

private def Near (p : ℕ) (t r : ℝ) : Prop := ∃ a : ℤ, |t-a*L p| < r

private lemma boxes (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    {r : ℝ} (hr : 0 < r) :
    ∃ (β : Type) (_ : Finite β) (f : ℝ → β),
      ∀ x y, f x = f y → ∀ p ∈ s, Near p (x-y) r := by
  let R (p : ℕ) (t : ℝ) := t - ⌊t/L p⌋ * L p
  have hR (p : ℕ) (h : p ∈ s) (t : ℝ) : 0 ≤ R p t ∧ R p t < L p := by
    have hL := pos (hs p h)
    have h₁ := (le_div_iff₀ hL).mp (Int.floor_le (t/L p))
    have h₂ := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (t/L p))
    unfold R; constructor <;> linarith
  let β := (p : s) → Fin (⌊L p.val / r⌋₊ + 1)
  let f (t : ℝ) : β := fun p ↦ ⟨⌊R p.val t / r⌋₊, Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right (hR _ p.property t).2.le hr.le))⟩
  refine ⟨β, inferInstance, f, fun x y he p h ↦ ?_⟩
  have he' : ⌊R p x/r⌋₊ = ⌊R p y/r⌋₊ := congrArg Fin.val (congrFun he ⟨p,h⟩)
  have hh (t : ℝ) : (⌊R p t/r⌋₊:ℝ)*r ≤ R p t ∧ R p t < ((⌊R p t/r⌋₊:ℝ)+1)*r :=
    ⟨(le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (hR p h t).1 hr.le)),
      (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)⟩
  have h₁ := hh x
  have h₂ := hh y
  rw [he'] at h₁
  refine ⟨⌊x/L p⌋ - ⌊y/L p⌋, ?_⟩
  rw [Int.cast_sub,abs_lt]
  unfold R at h₁ h₂
  constructor <;> linarith

/-- For any target t, an integer multiple of some admissible prime log
approximates t simultaneously modulo all the old logs. -/
private lemma hit (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (A : Set ℕ) (ha : A.Infinite) (hp : ∀ p ∈ A, Nat.Prime p) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∃ p ∈ A, ∃ a : ℤ, ∀ i ∈ s, Near i (a*L p-t) r := by
  obtain ⟨β,inst,f,hf⟩ := boxes s hs (half_pos hr)
  let : Infinite A := Set.infinite_coe_iff.mpr ha
  let color (p : A) := Set.range (fun a : ℤ ↦ f (a*L p.val))
  obtain ⟨p,q,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite color
  have hd := dense_addSubgroupClosure_pair_iff.mpr
    (irrat (hp _ p.property) (hp _ q.property) (fun h ↦ hne (Subtype.ext h)))
  obtain ⟨x,hx,hy⟩ := Metric.dense_iff.mp hd t _ (half_pos hr)
  obtain ⟨a,b,h⟩ := AddSubgroup.mem_closure_pair.mp hy
  rw [Metric.mem_ball, Real.dist_eq, ← h,zsmul_eq_mul,zsmul_eq_mul] at hx
  have hh : f (b*L q.val) ∈ color p := he.symm ▸ (show f (b*L q.val) ∈ color q from ⟨b,rfl⟩)
  obtain ⟨c,hc⟩ := hh
  refine ⟨p,p.property,a+c,fun i hi ↦ ?_⟩
  obtain ⟨d,hd'⟩ := hf _ _ hc i hi
  refine ⟨d,?_⟩
  rw [Int.cast_add,abs_lt]
  rw [abs_lt] at hx hd'
  constructor <;> linarith


private lemma select (I : Finset ℕ) (A : ℕ → Set ℕ)
    (ha : ∀ i ∈ I, (A i).Infinite) (hp : ∀ i ∈ I, ∀ p ∈ A i, Nat.Prime p)
    {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧ (∀ i ∈ I, ∃ p ∈ s, p ∈ A i) ∧
      ∃ k : ℤ, ∀ p ∈ s, Near p (k*L 2+log 3) r := by
  induction I using Finset.induction_on generalizing r with
  | empty => exact ⟨∅,by simp,by simp,0,by simp⟩
  | @insert i I hi ih =>
    have hd : 0 < r/3 := by positivity
    have hi' := Finset.mem_insert_self i I
    obtain ⟨s,hs,hA,k,hk⟩ := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)) hd
    obtain ⟨p,hp',a,h⟩ := hit (insert 2 s)
      (by simpa only [Finset.forall_mem_insert] using And.intro Nat.prime_two hs)
      _ (ha i hi') (hp i hi') (k*L 2+log 3) hd
    obtain ⟨b,hb⟩ := h 2 (Finset.mem_insert_self _ _)
    refine ⟨insert p s,?_,?_,k+b,?_⟩
    · simpa only [Finset.forall_mem_insert] using And.intro (hp i hi' p hp') hs
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨p,Finset.mem_insert_self _ _,hp'⟩
      obtain ⟨q,hq,hq'⟩ := hA _ hj
      exact ⟨q,Finset.mem_insert_of_mem hq,hq'⟩
    intro q hq
    rw [Int.cast_add]
    rw [abs_lt] at hb
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact ⟨a,abs_lt.mpr (by constructor <;> linarith)⟩
    obtain ⟨c,hc⟩ := h q (Finset.mem_insert_of_mem hq)
    obtain ⟨d,he⟩ := hk q hq
    refine ⟨c+d,?_⟩
    rw [Int.cast_add,abs_lt]
    rw [abs_lt] at hc he
    constructor <;> linarith

private lemma recur (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    {r : ℝ} (hr : 0 < r) (k : ℤ) (hk : ∀ p ∈ s, Near p (k*L 2+log 3) r)
    (T : ℕ) :
    ∃ u : ℕ, T < u ∧ ∀ p ∈ s, Near p (u*L 2+log 3) (2*r) := by
  obtain ⟨β,inst,f,hf⟩ := boxes s hs hr
  let g (a : ℕ) := f (a*L 2)
  obtain ⟨c,hc⟩ := Finite.exists_infinite_fiber g
  have hh := Set.infinite_coe_iff.mp hc
  obtain ⟨a,ha⟩ := hh.nonempty
  obtain ⟨b,hb,ht⟩ := hh.exists_gt (T+a+k.natAbs)
  obtain ⟨u,hu⟩ : ∃ u : ℕ, (u:ℤ) = k+b-a := ⟨(k+b-a).toNat,by omega⟩
  refine ⟨u,by omega,fun p hp ↦ ?_⟩
  have hg : g b = g a := (show g b = c from hb).trans (show g a = c from ha).symm
  obtain ⟨m,hm⟩ := hf _ _ hg p hp
  obtain ⟨n,hn⟩ := hk p hp
  refine ⟨m+n,?_⟩
  rw [← Int.cast_natCast (R := ℝ) u,hu,Int.cast_sub,Int.cast_add,Int.cast_natCast,
    Int.cast_natCast, Int.cast_add, abs_lt]
  rw [abs_lt] at hm hn
  constructor <;> linarith


private lemma convert_band {p k : ℕ} (hp : p.Prime) {r : ℝ}
    (h₁ : 2*r < log 2+log 3-log 5) (h₂ : 2*r < log 16-log 5-log 3)
    (h : Near p (k*L 2+log 3) (2*r)) :
    ∃ e : ℕ, 0 < e ∧ 5*2^k ≤ 2*p^e ∧ 5*p^e ≤ 16*2^k := by
  obtain ⟨a,ha⟩ := h
  rw [abs_lt] at ha
  have hk : 0 ≤ (k:ℝ)*L 2 := mul_nonneg (by positivity) (pos Nat.prime_two).le
  have he : 0 < a := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg (show (a:ℝ) ≤ 0 by exact_mod_cast hn) (pos hp).le
    linarith [Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<5)]
  set e := a.toNat
  have he' : 0 < e := by unfold e; omega
  rw [← Int.toNat_of_nonneg he.le, Int.cast_natCast] at ha
  have hp' := hp.pos
  unfold L at ha
  norm_num only [Nat.cast_ofNat] at ha
  refine ⟨e,he',?_,?_⟩
  · have hh : (5:ℝ)*2^k < 2*(p:ℝ)^e := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),
        Real.log_pow,Real.log_pow]
      linarith
    exact_mod_cast hh.le
  · have hh : (5:ℝ)*(p:ℝ)^e < 16*2^k := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),
        Real.log_pow,Real.log_pow]
      linarith
    exact_mod_cast hh.le

/-- One finite set meets all the prescribed infinite prime sets. All its
members have powers in [5M/2,16M/5] for arbitrarily large common M=2^k. -/
theorem align (I : Finset ℕ) (A : ℕ → Set ℕ)
    (ha : ∀ i ∈ I, (A i).Infinite) (hp : ∀ i ∈ I, ∀ p ∈ A i, Nat.Prime p) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧ (∀ i ∈ I, ∃ p ∈ s, p ∈ A i) ∧
      ∀ T : ℕ, ∃ k : ℕ, T < 2^k ∧
        ∀ p ∈ s, ∃ e : ℕ, 0 < e ∧ 5*2^k ≤ 2*p^e ∧ 5*p^e ≤ 16*2^k := by
  have h₁ : 0 < log 2+log 3-log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),sub_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h₂ : 0 < log 16-log 5-log 3 := by
    rw [sub_sub,← Real.log_mul (by norm_num) (by norm_num),sub_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  let r := min (log 2+log 3-log 5) (log 16-log 5-log 3) / 4
  have hr : 0 < r := div_pos (lt_min h₁ h₂) (by norm_num)
  have hlt : 2*r < min (log 2+log 3-log 5) (log 16-log 5-log 3) := by
    unfold r; linarith [lt_min h₁ h₂]
  obtain ⟨s,hs,hA,u,hu⟩ := select I A ha hp hr
  refine ⟨s,hs,hA,fun T ↦ ?_⟩
  obtain ⟨k,hk,h⟩ := recur s hs hr u hu T
  exact ⟨k,hk.trans (Nat.lt_two_pow_self),fun p hp' ↦
    convert_band (hs _ hp') (lt_min_iff.mp hlt).1 (lt_min_iff.mp hlt).2 (h p hp')⟩

end Yamamura.Research.PrimeBandAlignment
end
