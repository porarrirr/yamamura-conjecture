module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Algebra and the finite-box step for the simultaneous first-band obstruction. -/

namespace Yamamura.Research.SimultaneousFirstBand

open Finset Polynomial

/-- The closed scale ratio interval [7/8, 8/7] sends the entire
half-open third dyadic quartile into the first band of the other base. -/
public theorem whole_quartile_in_first_band {M Q n : ℕ}
    (hlo : 7*Q ≤ 8*M) (hhi : 7*M ≤ 8*Q)
    (hl : 3*M ≤ 2*n) (hr : 4*n < 7*M) :
    Q ≤ n ∧ n < 2*Q := by omega

/-- A first band has only one positive multiple of the leading power. -/
public theorem unique_multiple_in_first_band {Q n j : ℕ}
    (h : n < 2*Q) (hj : 0 < j) (hjn : j ≤ n) (hd : Q ∣ j) : j = Q := by
  obtain ⟨a, ha⟩ := hd
  have h1 : a ≠ 0 := by
    intro hz
    simp [hz] at ha
    omega
  by_contra hne
  have h2 : 2 ≤ a := by
    by_contra ht
    have : a = 1 := by omega
    exact hne (by simpa [this] using ha)
  have hb := Nat.mul_le_mul_left Q h2
  rw [← ha, Nat.mul_comm Q 2] at hb
  omega

/-- The integral polynomial with common denominator L, reduced modulo p. -/
@[expose] public noncomputable def clearedResidue (p n L : ℕ) : (ZMod p)[X] :=
  C (L : ZMod p) + ∑ j ∈ Icc 1 n, monomial j ((L / j : ℕ) : ZMod p)

/-- In a first band, only the term of power p^e survives. The common
denominator has exponent e at p, as does the lcm. -/
public theorem clearedResidue_eq_unit_monomial {p n L e : ℕ}
    (hp : p.Prime) (he : 0 < e) (hL : L ≠ 0)
    (hLd : ∀ j, 1 ≤ j → j ≤ n → j ∣ L)
    (hLval : L.factorization p = e)
    (hl : p^e ≤ n) (hu : n < 2*(p^e)) :
    clearedResidue p n L = monomial (p^e) ((L / p^e : ℕ) : ZMod p) ∧
      ((L / p^e : ℕ) : ZMod p) ≠ 0 := by
  have hq : 0 < p^e := pow_pos hp.pos _
  have hqd := hLd (p^e) hq hl
  have hLzero : (L : ZMod p) = 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact (hp.dvd_iff_one_le_factorization hL).mpr (by omega)
  have hterm (j : ℕ) (hj : j ∈ Icc 1 n) (hne : j ≠ p^e) :
      ((L / j : ℕ) : ZMod p) = 0 := by
    obtain ⟨ha, hb⟩ := mem_Icc.mp hj
    have hj0 : 0 < j := by omega
    have hjd := hLd j ha hb
    have hf : j.factorization p < e := by
      by_contra ht
      have hd := (hp.pow_dvd_iff_le_factorization hj0.ne').mpr (by omega : e ≤ j.factorization p)
      exact hne (unique_multiple_in_first_band hu hj0 hb hd)
    have hl0 : L / j ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hjd) hj0).ne'
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    apply (hp.dvd_iff_one_le_factorization hl0).mpr
    rw [Nat.factorization_div hjd, Finsupp.tsub_apply, hLval]
    omega
  constructor
  · rw [clearedResidue, hLzero, map_zero, zero_add]
    apply Finset.sum_eq_single (p^e)
    · intro j hj hjne
      rw [hterm j hj hjne, map_zero]
    · intro hbad
      exact (hbad (mem_Icc.mpr ⟨hq,hl⟩)).elim
  · have hl0 : L / p^e ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hqd) hq).ne'
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hf := (hp.dvd_iff_one_le_factorization hl0).mp hd
    rw [Nat.factorization_div hqd, Finsupp.tsub_apply,
      hLval, Nat.factorization_pow_self hp] at hf
    omega

/-- The product of values of a constant times a monomial is a square
if the root product is one and the number of factors is even. -/
public theorem square_monomial_product {R ι : Type*} [CommRing R]
    (S : Finset ι) (z : ι → R) (c : R) (q m : ℕ)
    (hz : ∏ i ∈ S, z i = 1) (hm : S.card = 2*m) :
    (∏ i ∈ S, c * z i ^ q) = (c ^ m) ^ 2 := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow, hz, one_pow,
    mul_one, Finset.prod_const, hm, Nat.mul_comm 2 m, pow_mul]

/-- Two sampled times hit the same finite box. Using multiples of a
fixed positive H makes their positive difference at least H. -/
public theorem repeated_box {G : Type*} [Fintype G] {H : ℕ}
    (hH : 0 < H) (box : ℕ → G) :
    ∃ i j : Fin (Fintype.card G + 1), i < j ∧ box (H*i.val) = box (H*j.val)
      ∧ H ≤ H*j.val-H*i.val := by
  obtain ⟨i,j,hn,hb⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin (Fintype.card G+1) ↦ box (H*x.val))
      (by simp)
  have hgap (a b : Fin (Fintype.card G+1)) (h : a < b) :
      H ≤ H*b.val-H*a.val := by
    have hh : a.val + 1 ≤ b.val := h
    have ht := Nat.mul_le_mul_left H hh
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨i,j,h,hb,hgap i j h⟩
  · exact ⟨j,i,h,hb.symm,hgap j i h⟩

private noncomputable def cell (g : ℕ) (hg : 0 < g) (x : ℝ) : Fin g :=
  ⟨⌊(g : ℝ) * Int.fract x⌋₊, by
    have gpos : (0 : ℝ) < g := by exact_mod_cast hg
    have h := (mul_lt_mul_of_pos_left (Int.fract_lt_one x) gpos)
    exact (Nat.floor_lt (mul_nonneg gpos.le (Int.fract_nonneg x))).2 (by simpa using h)⟩

private theorem fract_sub_lt_of_same_cell {g : ℕ} (hg : 0 < g) {x y : ℝ}
    (h : cell g hg x = cell g hg y) :
    |Int.fract y - Int.fract x| < 1 / (g : ℝ) := by
  have gpos : (0 : ℝ) < g := by exact_mod_cast hg
  have hfloor := congrArg Fin.val h
  change ⌊(g : ℝ)*Int.fract x⌋₊ = ⌊(g : ℝ)*Int.fract y⌋₊ at hfloor
  have hx := Nat.floor_le (mul_nonneg gpos.le (Int.fract_nonneg x))
  have hy := Nat.floor_le (mul_nonneg gpos.le (Int.fract_nonneg y))
  have hx' := Nat.lt_floor_add_one ((g : ℝ)*Int.fract x)
  have hy' := Nat.lt_floor_add_one ((g : ℝ)*Int.fract y)
  rw [hfloor] at hx hx'
  apply abs_lt.mpr
  constructor
  · rw [← neg_div]
    apply (div_lt_iff₀ gpos).2
    nlinarith
  · apply (lt_div_iff₀ gpos).2
    nlinarith

/-- Finite simultaneous real-frequency recurrence, with an explicit bound
and no independence assumption. Frequencies may be logarithmic ratios. -/
public theorem simultaneous_return {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (g : ι → ℕ) (hg : ∀ i, 0 < g i)
    {H : ℕ} (hH : 0 < H) :
    ∃ k : ℕ, H ≤ k ∧ k ≤ H * (∏ i, g i) ∧
      ∀ i, ∃ e : ℤ, |(k : ℝ)*α i - e| < 1/(g i : ℝ) := by
  classical
  let box (s : ℕ) (i : ι) := cell (g i) (hg i) ((s : ℝ)*α i)
  obtain ⟨i,j,hij,heq,hgap⟩ := repeated_box hH box
  have hab : H*i.val ≤ H*j.val := Nat.mul_le_mul_left H hij.le
  let k := H*j.val-H*i.val
  refine ⟨k,hgap,?_,?_⟩
  · have hj : j.val ≤ Fintype.card (∀ l, Fin (g l)) := by
      have := j.isLt
      omega
    exact (Nat.sub_le _ _).trans
      ((Nat.mul_le_mul_left _ hj).trans_eq (by simp [Fintype.card_pi]))
  · intro l
    let x := ((H*i.val : ℕ) : ℝ)*α l
    let y := ((H*j.val : ℕ) : ℝ)*α l
    have hc : cell (g l) (hg l) x = cell (g l) (hg l) y := congrFun heq l
    refine ⟨⌊y⌋ - ⌊x⌋, ?_⟩
    have hr : (k : ℝ)*α l - ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) =
        Int.fract y - Int.fract x := by
      simp only [k, Nat.cast_sub hab, Int.cast_sub, Int.fract, x, y]
      ring
    rw [hr]
    exact fract_sub_lt_of_same_cell (hg l) hc

/-- Actual simultaneous integer power scales. Taking b(i) to be the bit
length of the base p(i) gives an explicit finite upper bound on a
whole-block return beyond any supplied H. -/
public theorem integer_scale_return {ι : Type*} [Fintype ι]
    (p b : ι → ℕ) (hp : ∀ i, 2 ≤ p i) (hb : ∀ i, p i ≤ 2^b i)
    {H : ℕ} (hH : 0 < H) :
    ∃ k : ℕ, H ≤ k ∧ k ≤ H * (∏ i, (8*b i)) ∧
      ∀ i, ∃ e : ℕ, 0 < e ∧ 7 * p i ^ e ≤ 8 * 2 ^ k ∧ 7 * 2 ^ k ≤ 8 * p i ^ e := by
  let g (i : ι) := 8*b i
  have bg (i : ι) : 0 < b i := by
    by_contra h
    have hz : b i = 0 := by omega
    have hpb := hb i
    simp [hz] at hpb
    exact (not_le_of_gt (by decide : 1 < 2)) ((hp i).trans hpb)
  have hg (i : ι) : 0 < g i := Nat.mul_pos (by decide) (bg i)
  obtain ⟨k,hk,hu,he⟩ := simultaneous_return (fun i ↦ Real.log 2 / Real.log (p i : ℝ)) g hg hH
  refine ⟨k,hk,hu,?_⟩
  intro i
  obtain ⟨ej,hj⟩ := he i
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp1 : (1 : ℝ) < p i := by
    exact_mod_cast (show 1 < p i by have := hp i; omega)
  have hlogp : 0 < Real.log (p i : ℝ) := Real.log_pos hp1
  have hcap : Real.log (p i : ℝ) ≤ (b i : ℝ)*Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) (by exact_mod_cast hb i)
  have hgi : (0 : ℝ) < g i := by exact_mod_cast hg i
  have hr : Real.log (p i : ℝ)/(g i : ℝ) ≤ Real.log 2/8 := by
    apply (div_le_iff₀ hgi).2
    calc
      _ ≤ (b i : ℝ)*Real.log 2 := hcap
      _ = _ := by simp [g,Nat.cast_mul]; ring
  have heq : ((k : ℝ)*(Real.log 2/Real.log (p i : ℝ)) - (ej : ℝ)) *
      Real.log (p i : ℝ) = (k : ℝ)*Real.log 2 - (ej : ℝ)*Real.log (p i : ℝ) := by
    field_simp
  have hh : |(k : ℝ)*Real.log 2 - (ej : ℝ)*Real.log (p i : ℝ)| < Real.log 2/8 := by
    rw [← heq, abs_mul, abs_of_pos hlogp]
    exact (mul_lt_mul_of_pos_right hj hlogp).trans_le
      ((by ring : 1/(g i : ℝ)*Real.log (p i : ℝ) = Real.log (p i : ℝ)/(g i : ℝ)).trans_le hr)
  have ejpos : 0 < ej := by
    by_contra h
    have hjr : (ej : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt h)
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have ha := mul_le_mul_of_nonneg_right hkr h2.le
    have hz := mul_nonpos_of_nonpos_of_nonneg hjr hlogp.le
    have ht := (abs_lt.mp hh).2
    linarith
  let e := ej.toNat
  have her : (e : ℝ) = (ej : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ejpos.le
  have epos : 0 < e := by change 0 < ej.toNat; omega
  refine ⟨e,epos,?_⟩
  have hpow : (2 : ℝ) < (8/7 : ℝ)^8 := by norm_num
  have hn : Real.log 2/8 < Real.log (8/7 : ℝ) := by
    have h := Real.log_lt_log (by norm_num) hpow
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  let M : ℝ := 2^k
  let Q : ℝ := (p i : ℝ)^e
  have hM : 0 < M := pow_pos (by norm_num) _
  have hQ : 0 < Q := pow_pos (by linarith) _
  have hMlog : Real.log M = (k : ℝ)*Real.log 2 := Real.log_pow _ _
  have hQlog : Real.log Q = (ej : ℝ)*Real.log (p i : ℝ) := by
    change Real.log ((p i : ℝ)^e) = _
    rw [Real.log_pow, her]
  have hab := abs_lt.mp (hh.trans hn)
  have hMQ : M/Q < (8/7 : ℝ) := by
    apply (Real.log_lt_log_iff (div_pos hM hQ) (by norm_num)).1
    simpa only [Real.log_div hM.ne' hQ.ne', hMlog, hQlog] using hab.2
  have hQM : Q/M < (8/7 : ℝ) := by
    apply (Real.log_lt_log_iff (div_pos hQ hM) (by norm_num)).1
    rw [Real.log_div hQ.ne' hM.ne', hMlog, hQlog]
    linarith [hab.1]
  have hm1 := (div_lt_iff₀ hQ).1 hMQ
  have hm2 := (div_lt_iff₀ hM).1 hQM
  have hr1 : 7*Q ≤ 8*M := by linarith
  have hr2 : 7*M ≤ 8*Q := by linarith
  dsimp [M,Q] at hr1 hr2
  exact ⟨by exact_mod_cast hr1, by exact_mod_cast hr2⟩

private theorem lcm_factorization_le {S : Finset ℕ} {p e : ℕ}
    (hS : ∀ j ∈ S, j ≠ 0)
    (hval : ∀ j ∈ S, j.factorization p ≤ e) :
    (S.lcm id).factorization p ≤ e := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have hs : ∀ i ∈ S, i ≠ 0 := fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    have hv : ∀ i ∈ S, i.factorization p ≤ e :=
      fun i hi ↦ hval i (Finset.mem_insert_of_mem hi)
    have hn : S.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hs
    rw [Finset.lcm_insert]
    change (Nat.lcm j (S.lcm id)).factorization p ≤ e
    rw [Nat.factorization_lcm (hS j (Finset.mem_insert_self _ _)) hn, Finsupp.sup_apply]
    exact sup_le (hval j (Finset.mem_insert_self _ _)) (ih hs hv)

/-- First-band exponent for the actual least common denominator. -/
public theorem lcm_exponent_in_first_band {p n e : ℕ}
    (hp : p.Prime) (hl : p^e ≤ n) (hu : n < 2*p^e) :
    ((Icc 1 n).lcm id).factorization p = e := by
  let S := Icc 1 n
  have hs : ∀ j ∈ S, j ≠ 0 := by
    intro j hj
    have := (mem_Icc.mp hj).1
    omega
  have hSn : S.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hs
  have hd : p^e ∣ S.lcm id :=
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨pow_pos hp.pos _,hl⟩)
  have hge := (hp.pow_dvd_iff_le_factorization hSn).1 hd
  apply le_antisymm _ hge
  apply lcm_factorization_le hs
  intro j hj
  by_contra h
  have hje : e+1 ≤ j.factorization p := by omega
  have hdiv := (hp.pow_dvd_iff_le_factorization (hs j hj)).2 hje
  have h1 : p^(e+1) ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero (hs j hj)) hdiv
  have h2 : 2*p^e ≤ p^(e+1) := by
    rw [pow_succ, Nat.mul_comm (p^e) p]
    exact Nat.mul_le_mul_right _ hp.two_le
  exact (not_lt_of_ge (h2.trans (h1.trans (mem_Icc.mp hj).2))) hu

/-- Direct connection: for recurring entire Q3 blocks and for every prime in
the finite input panel, the actual lcm-cleared residue is a nonzero monomial. -/
public theorem entire_blocks_without_contacts {ι : Type*} [Fintype ι]
    (p b : ι → ℕ) (hp : ∀ i, (p i).Prime) (hb : ∀ i, p i ≤ 2^b i)
    {H : ℕ} (hH : 0 < H) :
    ∃ k : ℕ, H ≤ k ∧ k ≤ H * (∏ i, (8*b i)) ∧
      ∀ n : ℕ, 3*2^k ≤ 2*n → 4*n < 7*2^k →
        ∀ i, ∃ e : ℕ, 0 < e ∧ p i ^ e ≤ n ∧ n < 2*p i ^ e ∧
          clearedResidue (p i) n ((Icc 1 n).lcm id) =
            monomial (p i ^ e) ((((Icc 1 n).lcm id) / p i ^ e : ℕ) : ZMod (p i)) ∧
          ((((Icc 1 n).lcm id) / p i ^ e : ℕ) : ZMod (p i)) ≠ 0 := by
  obtain ⟨k,hk,hu,hscale⟩ := integer_scale_return p b (fun i ↦ (hp i).two_le) hb hH
  refine ⟨k,hk,hu,?_⟩
  intro n hnl hnu i
  obtain ⟨e,he,hlo,hhi⟩ := hscale i
  obtain ⟨hl,hr⟩ := whole_quartile_in_first_band hlo hhi hnl hnu
  have hL : (Icc 1 n).lcm id ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro j hj
    change j ≠ 0
    have := (mem_Icc.mp hj).1
    omega
  have hd : ∀ j, 1 ≤ j → j ≤ n → j ∣ (Icc 1 n).lcm id :=
    fun _ ha hb ↦ Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨ha,hb⟩)
  exact ⟨e,he,hl,hr,clearedResidue_eq_unit_monomial (hp i) he hL hd
    (lcm_exponent_in_first_band (hp i) hl hr) hl hr⟩

end Yamamura.Research.SimultaneousFirstBand
