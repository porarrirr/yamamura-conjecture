module

public import Yamamura.Research.OddSquareGalois
public import Yamamura.Research.TruncatedLogConductorProduct
import Yamamura.Research.ActualBinaryResultant
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Yamamura.Research.ClearedTruncatedLog
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Multiplicity
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Yamamura.Research.SecondBandCoefficients
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The top resultant cannot vanish on an entire fibre of the m-th power map

The interpolation argument up to `strong_row_cut` adapts #623
(e3fcf5e9755794cce5474fd9339b4fb9de2bbb18).
Below we derive its input rows from a prime divisor of the actual integer
resultant and also treat residue characteristics at most the degree.
-/

@[expose] public section
namespace Yamamura.Research.FullSquareFibre

open Polynomial Finset ClearedTruncatedLog

variable {F : Type*} [Field F] {m n p : ℕ}

private noncomputable def poleProduct (q j : ℕ) (t : F) : F[X] :=
  ∏ k ∈ (range q).erase j, (X + C (t * k))

private noncomputable def numerator (q : ℕ) (t y : F) : F[X] :=
  ∑ j ∈ range q, C (y^j) * poleProduct q j t

private theorem geom_zero (q : ℕ) (y : F) (hy : y ≠ 1) (hpow : y^q=1) :
    ∑ j ∈ range q, y^j = 0 := by
  have h := geom_sum_mul y q
  rw [hpow, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hy)

private theorem product_data (q j : ℕ) (t : F) (hj : j ∈ range q) :
    (poleProduct q j t).Monic ∧ (poleProduct q j t).natDegree=q-1 := by
  constructor
  · exact monic_prod_of_monic _ _ fun i _ ↦ monic_X_add_C _
  · unfold poleProduct
    rw [natDegree_prod]
    · simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one,
        card_erase_of_mem hj, card_range]
    · exact fun i _ ↦ (monic_X_add_C (t * i)).ne_zero

/-- The torsion condition cancels the top coefficient exactly. -/
private theorem numerator_degree (q : ℕ) (hq : 2 ≤ q) (t y : F) (hy : y ≠ 1)
    (hpow : y^q=1) : (numerator q t y).natDegree ≤ q-2 := by
  have hle : (numerator q t y).natDegree ≤ q-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (product_data q j t hj).2.le
  have hc : (numerator q t y).coeff (q-1) = 0 := by
    unfold numerator
    rw [finsetSum_coeff]
    refine (sum_congr rfl ?_).trans (geom_zero q y hy hpow)
    intro j hj
    rw [coeff_C_mul, ← (product_data q j t hj).2, coeff_natDegree,
      (product_data q j t hj).1, mul_one]
  by_contra h
  have he : (numerator q t y).natDegree = q-1 := by omega
  have hne : numerator q t y ≠ 0 := by
    intro hzero
    simp only [hzero, natDegree_zero] at he
    omega
  rw [← he, coeff_natDegree] at hc
  exact hne (leadingCoeff_eq_zero.mp hc)

private theorem numerator_nonzero (q : ℕ) (hq : 0 < q) (t y : F)
    (hunits : ∀ k ∈ (range q).erase 0, t*(k:F) ≠ 0) :
    numerator q t y ≠ 0 := by
  intro h
  have hz := congrArg (eval 0) h
  unfold numerator at hz
  rw [eval_finsetSum, sum_eq_single 0] at hz
  · simp only [pow_zero, eval_mul, eval_C, one_mul, eval_zero] at hz
    simp only [poleProduct, eval_prod, eval_add, eval_X, eval_C, zero_add] at hz
    exact (prod_ne_zero_iff.mpr hunits) hz
  · intro b hb hb0
    simp only [eval_mul, eval_C, poleProduct, eval_prod, eval_add, eval_X, zero_add]
    rw [prod_eq_zero (i := 0) (mem_erase.mpr ⟨Ne.symm hb0, mem_range.mpr hq⟩)]
    · rw [mul_zero]
    · simp
  · simp [hq]

private theorem numerator_eval (q : ℕ) (t y z : F)
    (h : ∀ i ∈ range q, z+t*(i:F) ≠ 0) :
    (numerator q t y).eval z =
      (∏ i ∈ range q, (z+t*(i:F))) * ∑ j ∈ range q, y^j/(z+t*(j:F)) := by
  simp only [numerator, eval_finsetSum, eval_mul, eval_C, poleProduct,
    eval_prod, eval_add, eval_X, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← mul_prod_erase (range q) (fun i ↦ z+t*(i:F)) hj]
  rw [div_eq_mul_inv]
  let A := z+t*(j:F)
  let B := ∏ i ∈ (range q).erase j, (z+t*(i:F))
  change y^j*B = (A*B)*(y^j*A⁻¹)
  symm
  calc
    (A*B)*(y^j*A⁻¹) = (A*A⁻¹)*(y^j*B) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ (h j hj), one_mul]

/-- Row vanishing on t−1 distinct points contradicts a maximal relative length. -/
private theorem strong_row_cut (q t : ℕ) (hq : 2 ≤ q) (ht : q ≤ t)
    (u y : F) (hy : y ≠ 1) (hpow : y^q=1)
    (hunits : ∀ k ∈ (range q).erase 0, u*(k:F) ≠ 0)
    (f : Fin (t-1) → F) (hf : Function.Injective f)
    (heval : ∀ j, (numerator q u y).eval (f j)=0) : False := by
  apply numerator_nonzero q (by omega) u y hunits
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf heval
  rw [Fintype.card_fin]
  have h := numerator_degree q hq u y hy hpow
  omega


private theorem blocks (f : ℕ → F) (m s : ℕ) :
    ∑ k ∈ range (m*s), f k = ∑ j ∈ range s, ∑ i ∈ range m, f (m*j+i) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ s]

/-- Fold in blocks of m. The constant affects only the last coordinate. -/
theorem rows_of_fibre {x w : F} (hm : 1 < m) (hx : x ≠ 0)
    (hw : IsPrimitiveRoot w m) (a : ℕ → F) (c : F)
    (hv : ∀ r : ℕ, c + ∑ k ∈ range (m^2), a (k+1) * (x * w^r)^(k+1) = 0)
    {i : ℕ} (hi : i < m-1) :
    ∑ j ∈ range m, a (m*j+i+1) * (x^m)^j = 0 := by
  classical
  let b (l : ℕ) := x^(l+1) * ∑ j ∈ range m, a (m*j+l+1) * (x^m)^j
  let P : F[X] := C c * X^(m-1) + ∑ l ∈ range m, C (b l) * X^l
  have deg : P.natDegree ≤ m-1 := by
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le
    apply natDegree_sum_le_of_forall_le
    intro l hl
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans
      (Nat.le_sub_one_of_lt (mem_range.mp hl)))
  have hw0 : w ≠ 0 := hw.ne_zero (by omega)
  have vanish (r : Fin m) : P.eval (w^r.val) = 0 := by
    set z := w ^ r.val
    have hz : z^m = 1 := by rw [show z = w^r.val from rfl, pow_right_comm, hw.pow_eq_one, one_pow]
    have h := hv r.val
    rw [sq, blocks, sum_comm] at h
    apply (mul_eq_zero.mp (show z * P.eval z = 0 from ?_)).resolve_left (pow_ne_zero _ hw0)
    simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum,
      mul_add, mul_sum]
    rw [mul_left_comm z c, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m), hz, mul_one]
    refine Eq.trans ?_ h
    congr 1
    apply sum_congr rfl
    intro l _
    simp only [b, mul_sum, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [← show z = w ^ r.val from rfl, Nat.add_assoc, pow_add (x*z), pow_mul,
      mul_pow x z m, hz, mul_one, mul_pow x z]
    ring
  have he : P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (fun r s h => Fin.ext (hw.pow_inj r.isLt s.isLt h)) vanish
    (by rw [Fintype.card_fin]; omega)
  have h := congrArg (fun Q : F[X] => Q.coeff i) he
  change P.coeff i = (0 : F[X]).coeff i at h
  simp only [P, coeff_add, coeff_C_mul_X_pow, ite_eq_right hi.ne, zero_add, finsetSum_coeff,
    coeff_zero] at h
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega : i < m))
    (fun l _ hl => by rw [ite_eq_right (Ne.symm hl)]), ite_eq_left rfl] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx)

private theorem index_le (i j : ℕ) (hi : i < m) (hj : j < m) :
    m*j+i+1 ≤ m^2 := by
  calc
    m*j+i+1 ≤ m*(j+1) := by rw [Nat.mul_succ]; omega
    _ ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_left _ hj

private theorem above [CharP F p] (hp : p.Prime) (hm : 1 < m) (hbig : m^2 < p)
    {y : F} (hy : IsPrimitiveRoot y m)
    (hrow : ∀ i < m-1, ∑ j ∈ range m, ((denominator (m^2) / (m*j+i+1) : ℕ) : F) * y^j = 0) :
    False := by
  let D := denominator (m^2)
  have hD : (D : F) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff F p]
    have h : ¬ p^1 ∣ D := prime_pow_not_dvd_bandLCM hp (by decide) (by simpa)
    simpa only [pow_one] using h
  have hmp : m < p := (Nat.le_self_pow (by decide : 2 ≠ 0) m).trans_lt hbig
  have unit (a : ℕ) (ha : 0 < a) (hal : a ≤ m^2) : (a : F) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff F p]
    exact fun h => hbig.not_ge ((Nat.le_of_dvd ha h).trans hal)
  refine strong_row_cut m m hm le_rfl (m : F) y (hy.ne_one hm) hy.pow_eq_one ?_
    (fun i => ((i.val+1 : ℕ) : F)) ?_ ?_
  · intro k hk
    obtain ⟨hk0, hk⟩ := mem_erase.mp hk
    rw [← Nat.cast_mul]
    exact unit _ (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hk0))
      (by rw [sq]; exact Nat.mul_le_mul_left _ (mem_range.mp hk).le)
  · intro i j h
    have ht : i.val + 1 ≡ j.val + 1 [MOD p] := (CharP.cast_eq_iff_mod_eq F p).mp h
    exact Fin.ext (Nat.succ.inj (ht.eq_of_lt_of_lt (by omega) (by omega)))
  · intro i
    have h (j : ℕ) (hj : j ∈ range m) : m*j+i.val+1 ≤ m^2 :=
      index_le _ _ (by omega) (mem_range.mp hj)
    have eq (j : ℕ) : ((i.val+1 : ℕ) : F) + (m : F)*j = ((m*j+i.val+1 : ℕ) : F) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, add_comm (i.val+1), ← Nat.add_assoc]
    have nz (j : ℕ) (hj : j ∈ range m) :
        ((i.val+1 : ℕ) : F) + (m : F)*j ≠ 0 := by
      rw [eq]
      exact unit _ (Nat.succ_pos _) (h j hj)
    rw [numerator_eval _ _ _ _ nz]
    apply mul_eq_zero_of_right
    apply (mul_eq_zero.mp (show (D : F) * _ = 0 from ?_)).resolve_left hD
    rw [mul_sum]
    refine Eq.trans ?_ (hrow i i.isLt)
    apply sum_congr rfl
    intro j hj
    have hmul : ((D / (m*j+i.val+1) : ℕ) : F) * ((m*j+i.val+1 : ℕ) : F) = (D : F) := by
      have hd : m*j+i.val+1 ∣ D := dvd_bandLCM _ _ (Nat.succ_pos _) (h j hj)
      rw [← Nat.cast_mul, Nat.div_mul_cancel hd]
    rw [← mul_div_assoc, div_eq_iff (nz j hj), eq, mul_right_comm _ (y ^ j), hmul]

/-- At small characteristics pick the row containing the largest p-power.
Its spacing m is a unit and the p-power is larger than the row length. -/
private theorem below [CharP F p] (hp : p.Prime) (hm : 1 < m)
    (hcop : p.Coprime m) (hsmall : p ≤ m^2)
    {y : F} (hy : IsPrimitiveRoot y m)
    (hrow : ∀ i < m-1, ∑ j ∈ range m, ((denominator (m^2) / (m*j+i+1) : ℕ) : F) * y^j = 0) :
    False := by
  let e := Nat.log p (m^2)
  let t := p ^ e
  let D := denominator (m^2)
  have ht : 0 < t := Nat.pow_pos hp.pos
  have ht' : t ≤ m^2 := Nat.pow_log_le_self _ (by positivity)
  have hu : m^2 < p^(e+1) := Nat.lt_pow_succ_log_self hp.one_lt _
  have hmt : m < t := by
    have he : 0 < e := Nat.log_pos hp.one_lt hsmall
    have hpt : p ≤ t := Nat.le_self_pow he.ne' _
    by_contra! hn
    rw [pow_succ p e] at hu
    exact hu.not_ge (by rw [sq]; exact Nat.mul_le_mul hn (hpt.trans hn))
  have hc : t.Coprime m := hcop.pow_left _
  let i := (t-1) % m
  let j := (t-1) / m
  have hij : m*j+i+1 = t := by
    rw [add_comm (m*j) i, show i+m*j = t-1 from Nat.mod_add_div _ _, Nat.sub_add_cancel ht]
  have hi : i < m-1 := by
    have hlt : i < m := Nat.mod_lt _ (by omega)
    by_contra! hh
    have hd : m ∣ t := ⟨j+1, by rw [Nat.mul_succ]; omega⟩
    exact hm.ne' (Nat.eq_one_of_dvd_coprimes hc hd (dvd_refl _))
  have hj : j < m := by
    rw [show j = (t-1)/m from rfl, Nat.div_lt_iff_lt_mul (by omega : 0 < m), ← sq]
    omega
  have hmax : ¬ p^(e+1) ∣ D := prime_pow_not_dvd_bandLCM hp (by omega) hu
  have hd : t ∣ D := dvd_bandLCM _ _ ht ht'
  have hv := hrow i hi
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)] at hv
  · rw [hij] at hv
    have hz := (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ (hy.ne_zero (by omega)))
    exact (prime_dvd_quotient_iff_not_pow_dvd hp hd hmax hd).mp
      ((CharP.cast_eq_zero_iff F p _).mp hz) (dvd_refl _)
  · intro l hl hne
    rw [mem_range] at hl
    have hld : m*l+i+1 ∣ D := dvd_bandLCM _ _ (Nat.succ_pos _) (index_le _ _ (by omega) hl)
    apply mul_eq_zero_of_left
    rw [CharP.cast_eq_zero_iff F p, prime_dvd_quotient_iff_not_pow_dvd hp hd hmax hld]
    intro hd'
    have hcon : m*l+i+1 ≡ m*j+i+1 [MOD t] := by
      rw [hij]
      exact (Nat.modEq_zero_iff_dvd.mpr hd').trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl t)).symm
    have hcancel := Nat.ModEq.cancel_left_of_coprime hc (hcon.add_right_cancel'
      |>.add_right_cancel')
    exact hne (hcancel.eq_of_lt_of_lt (hl.trans hmt) (hj.trans hmt))

/-- Over the algebraic closure, no full fibre above a primitive m-th root
can vanish, at any prime characteristic coprime to m. -/
theorem no_fibre [CharP F p] (hp : p.Prime) (hm : 1 < m) (hcop : p.Coprime m)
    {x w : F} (hx : IsPrimitiveRoot x (m^2)) (hw : IsPrimitiveRoot w m)
    (hv : ∀ r : ℕ, eval₂ (algebraMap ℤ F) (x*w^r)
      (integralPoly (m^2) (denominator (m^2))) = 0) : False := by
  have hy := hx.pow (by positivity) (sq m)
  have h (i : ℕ) (hi : i < m-1) :
      ∑ j ∈ range m, ((denominator (m^2) / (m*j+i+1) : ℕ) : F) * (x^m)^j = 0 := by
    apply rows_of_fibre hm (hx.ne_zero (by positivity)) hw
      (fun k => ((denominator (m^2) / k : ℕ) : F)) (denominator (m^2)) _ hi
    intro r
    have evC (d : ℕ) : eval₂ (algebraMap ℤ F) (x*w^r) (C (d : ℤ)) = (d : F) := by
      rw [eval₂_C, map_natCast]
    simpa only [integralPoly, eval₂_add, evC, eval₂_finsetSum, eval₂_mul, eval₂_X_pow] using hv r
  rcases le_or_gt p (m^2) with hl | hl
  · exact below hp hm hcop hl hy h
  · exact above hp hm hl hy h

/-- Strip the Sylvester padding even when the degree of A drops modulo p. -/
private theorem common_root [CharP F p] [IsAlgClosed F]
    (A : ℤ[X]) (hr : (p : ℤ) ∣ (cyclotomic n ℤ).resultant A) :
    ∃ x : F, (cyclotomic n F).IsRoot x ∧ eval₂ (algebraMap ℤ F) x A = 0 := by
  let B := A.map (algebraMap ℤ F)
  let P := cyclotomic n F
  have hpad : P.resultant B P.natDegree A.natDegree = 0 := by
    have h : algebraMap ℤ F ((cyclotomic n ℤ).resultant A) = 0 := by
      obtain ⟨a, ha⟩ := hr
      rw [ha, map_mul, map_natCast, CharP.cast_eq_zero F p, zero_mul]
    rw [← resultant_map_map, map_cyclotomic, natDegree_cyclotomic] at h
    simpa only [P, natDegree_cyclotomic] using h
  have hzero : P.resultant B = 0 := by
    have hm : P.Monic := cyclotomic.monic _ _
    have h := resultant_add_right_deg P B P.natDegree B.natDegree
      (A.natDegree - B.natDegree) le_rfl
    rw [Nat.add_sub_of_le (show B.natDegree ≤ A.natDegree from natDegree_map_le),
      hm.coeff_natDegree, one_pow, one_mul, hpad] at h
    exact h.symm
  have h := (resultant_eq_zero_iff.mp hzero).2
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F] at h
  push Not at h
  obtain ⟨x, ha, hb⟩ := h
  rw [← eval_map_algebraMap, Algebra.algebraMap_self, Polynomial.map_id] at ha hb
  exact ⟨x, ha, by rw [eval₂_eq_eval_map]; exact hb⟩

private theorem orbit [CharP F p] (hp : p.Prime) (A : ℤ[X]) {x w : F} {s : ℕ}
    (hx : eval₂ (algebraMap ℤ F) x A = 0)
    (h₁ : x^(p^s) = x*w) (h₂ : w^(p^s) = w) (r : ℕ) :
    eval₂ (algebraMap ℤ F) (x*w^r) A = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  induction r with
  | zero => simpa only [pow_zero, mul_one] using hx
  | succ r ih =>
    have h := congrArg (iterateFrobenius F p s) ih
    rw [hom_eval₂, RingHom.ext_int ((iterateFrobenius F p s).comp (algebraMap ℤ F))
      (algebraMap ℤ F), map_zero,
      iterateFrobenius_def, mul_pow, h₁, pow_right_comm w, h₂, mul_assoc, ← pow_succ'] at h
    exact h

/-- Every prime divisor prime to m of the top resultant obstructs a
maximal relative Frobenius orbit. No condition on valuation parity. -/
theorem not_coprime_step (hm : 1 < m) (hp : p.Prime) (hcop : p.Coprime m)
    (hr : (p : ℤ) ∣ (cyclotomic (m^2) ℤ).resultant
      (integralPoly (m^2) (denominator (m^2))))
    {s k : ℕ} (he : p^s = 1 + m*k) : ¬ k.Coprime m := by
  intro hk
  have : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨x, hx', ha⟩ := common_root (F := K) (p := p) _ hr
  have : NeZero ((m^2 : ℕ) : K) :=
    ⟨fun hz => hp.coprime_iff_not_dvd.mp (hcop.pow_right 2)
      ((CharP.cast_eq_zero_iff K p _).mp hz)⟩
  have hx := isRoot_cyclotomic_iff.mp hx'
  have hy := hx.pow (by positivity) (sq m)
  have hw := hy.pow_of_coprime k hk
  apply no_fibre hp hm hcop hx hw
  apply orbit hp _ ha (s := s)
  · rw [he, pow_add, pow_one, pow_mul]
  · rw [he, pow_add, pow_one, pow_mul, hw.pow_eq_one, one_pow, mul_one]

/-- For prime root q the lifting test holds for every order exponent s
and every actual upper divisor p distinct from q. -/
theorem lift (hq : m.Prime) (hp : p.Prime) (hcop : p.Coprime m)
    (hr : (p : ℤ) ∣ (cyclotomic (m^2) ℤ).resultant
      (integralPoly (m^2) (denominator (m^2))))
    {s : ℕ} (hs : p^s ≡ 1 [MOD m]) : p^s ≡ 1 [MOD m^2] := by
  have h1 : 1 ≤ p^s := Nat.one_le_pow _ _ hp.pos
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h1).mp hs.symm
  have hn := not_coprime_step hq.one_lt hp hcop hr (s := s) (k := k) (by omega)
  have hd : m ∣ k := by
    by_contra h
    exact hn (hq.coprime_iff_not_dvd.mpr h).symm
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' h1, hk, sq]
  exact Nat.mul_dvd_mul_left _ hd

/-- At a pure prime-power degree, the residue characteristic itself
divides none of the nontrivial conductor factors. -/
theorem unramified {d e : ℕ} (hp : p.Prime) (hd : 1 < d) (he : 0 < e) :
    ¬ (p : ℤ) ∣ (cyclotomic d ℤ).resultant
      (integralPoly (p^e) (denominator (p^e))) := by
  intro hr
  have : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨x, hx, ha⟩ := common_root (F := K) (p := p) _ hr
  have hx0 : x ≠ 0 := by
    intro h
    rw [IsRoot.def, h, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ hd] at hx
    exact one_ne_zero hx
  let D := denominator (p^e)
  have hpos : 0 < p^e := Nat.pow_pos hp.pos
  have hdD : p^e ∣ D := dvd_bandLCM _ _ hpos le_rfl
  have hmax : ¬ p^(e+1) ∣ D :=
    prime_pow_not_dvd_bandLCM hp (by omega) (Nat.pow_lt_pow_right hp.one_lt (by omega))
  have hz : (D : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr
    ((dvd_pow_self p he.ne').trans hdD)
  change eval₂ _ x (integralPoly _ D) = 0 at ha
  simp only [integralPoly, eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_X_pow] at ha
  rw [eval₂_C, map_natCast, hz, zero_add] at ha
  rw [sum_eq_single_of_mem (p^e-1) (mem_range.mpr (by omega))] at ha
  · rw [Nat.sub_add_cancel hpos, eval₂_C, map_natCast] at ha
    have hz' := (mul_eq_zero.mp ha).resolve_right (pow_ne_zero _ hx0)
    exact (prime_dvd_quotient_iff_not_pow_dvd hp hdD hmax hdD).mp
      ((CharP.cast_eq_zero_iff K p _).mp hz') (dvd_refl _)
  · intro i hi hne
    rw [mem_range] at hi
    have hdiv : i+1 ∣ D := dvd_bandLCM _ _ (Nat.succ_pos _) hi
    apply mul_eq_zero_of_left
    rw [eval₂_C, map_natCast, CharP.cast_eq_zero_iff K p, prime_dvd_quotient_iff_not_pow_dvd hp hdD hmax hdiv]
    exact fun h => (by have := Nat.le_of_dvd (Nat.succ_pos i) h; omega)

/-- Simultaneously adjust the exponent at all primes of m by LTE.
If s kills every residue modulo the *distinct* prime divisors, the top
resultant forces at least one lift past its full exponent in m. -/
theorem some_lift (hm : 1 < m) (ho : Odd m) (hp : p.Prime) (hcop : p.Coprime m)
    (hr : (p : ℤ) ∣ (cyclotomic (m^2) ℤ).resultant
      (integralPoly (m^2) (denominator (m^2))))
    {s : ℕ} (hs : 0 < s) (hkill : ∀ r : ℕ, r.Prime → r ∣ m → r ∣ p^s-1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r^(m.factorization r + 1) ∣ p^s-1 := by
  by_contra! h
  let a := p^s - 1
  let t := m / m.gcd a
  have hm0 : m ≠ 0 := by omega
  have ha : a ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hs.ne' hp.one_lt)
  have ht : t ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m a))
    (Nat.gcd_pos_of_pos_left a (by omega))).ne'
  have hb : p^(s*t) - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (mul_ne_zero hs.ne' ht) hp.one_lt)
  have hval (r : ℕ) (hrp : r.Prime) (hrm : r ∣ m) :
      (p^(s*t)-1).factorization r = m.factorization r := by
    have : Fact r.Prime := ⟨hrp⟩
    have hro : Odd r := Odd.of_dvd_nat ho hrm
    have hnp : ¬ r ∣ p^s := hrp.coprime_iff_not_dvd.mp
      ((hcop.symm.coprime_dvd_left hrm).pow_right _)
    have hle : a.factorization r ≤ m.factorization r := by
      apply Nat.le_of_not_lt
      exact fun hh => h r hrp hrm ((hrp.pow_dvd_iff_le_factorization ha).mpr hh)
    have he : (p^(s*t)-1).factorization r = a.factorization r + t.factorization r := by
      have hl := Nat.multiplicity_pow_sub_pow hro (Nat.one_lt_pow hs.ne' hp.one_lt)
        (hkill r hrp hrm) hnp ht
      rw [one_pow] at hl
      rw [pow_mul, Nat.factorization_def _ hrp, Nat.factorization_def a hrp,
        Nat.factorization_def t hrp]
      exact hl
    rw [he, show t = m / m.gcd a from rfl, Nat.factorization_div (Nat.gcd_dvd_left m a),
      Nat.factorization_gcd hm0 ha, Finsupp.tsub_apply, Finsupp.inf_apply, inf_eq_right.mpr hle]
    omega
  have hd : m ∣ p^(s*t)-1 := by
    apply (Nat.factorization_le_iff_dvd hm0 hb).mp
    intro r
    by_cases hz : m.factorization r = 0
    · rw [hz]; exact Nat.zero_le _
    exact (hval r (Nat.prime_of_mem_primeFactors
      (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]))
        (Nat.dvd_of_factorization_pos hz)).ge
  obtain ⟨k, hk⟩ := hd
  have hn := not_coprime_step hm hp hcop hr (s := s*t) (k := k) (by omega)
  obtain ⟨r, hrp, hrk, hrm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hk0 : k ≠ 0 := fun he => hb (by rw [hk, he, mul_zero])
  have he := hval r hrp hrm
  rw [hk, Nat.factorization_mul hm0 hk0, Finsupp.add_apply] at he
  have := (hrp.dvd_iff_one_le_factorization hk0).mp hrk
  omega

theorem prime_power_lift {q a : ℕ} (hq : q.Prime) (ho : Odd q) (ha : 0 < a) (hp : p.Prime)
    (hr : (p : ℤ) ∣ (cyclotomic ((q^a)^2) ℤ).resultant
      (integralPoly ((q^a)^2) (denominator ((q^a)^2)))) :
    p^(q-1) ≡ 1 [MOD q^(a+1)] := by
  have hm := Nat.one_lt_pow ha.ne' hq.one_lt
  have hc : p.Coprime q := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
    rw [← pow_mul] at hr
    exact unramified hp (Nat.one_lt_pow (by omega : a*2 ≠ 0) hp.one_lt) (by omega) hr
  have hf : p^(q-1) ≡ 1 [MOD q] := by
    simpa only [Nat.totient_prime hq] using Nat.ModEq.pow_totient hc
  have h1 : 1 ≤ p^(q-1) := Nat.one_le_pow _ _ hp.pos
  obtain ⟨r, hrp, hrq, hd⟩ := some_lift hm (ho.pow) hp (hc.pow_right a) hr
    (show 0 < q-1 from Nat.sub_pos_of_lt hq.one_lt) (by
      intro r hrp hrq
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hrp hq).mp (hrp.dvd_of_dvd_pow hrq)
      exact (Nat.modEq_iff_dvd' h1).mp hf.symm)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hrp hq).mp (hrp.dvd_of_dvd_pow hrq)
  rw [hrp.factorization_pow, Finsupp.single_eq_same] at hd
  exact ((Nat.modEq_iff_dvd' h1).mpr hd).symm

open TruncatedLogConductorProduct

/-- The degree is kept fixed when the top conductor is deleted. -/
noncomputable def lower (n : ℕ) : ℤ :=
  ∏ d ∈ (n.divisors.erase 1).erase n,
    (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

private theorem survive (hn : 1 < n)
    (ht : ¬ (p : ℤ) ∣ (cyclotomic n ℤ).resultant (integralPoly n (denominator n)))
    (hl : Odd ((lower n).natAbs.factorization p)) :
    Odd ((conductorProduct n).natAbs.factorization p) := by
  have hu : n ∈ n.divisors.erase 1 :=
    mem_erase.mpr ⟨hn.ne', Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩⟩
  have he : conductorProduct n =
      (cyclotomic n ℤ).resultant (integralPoly n (denominator n)) * lower n :=
    (mul_prod_erase _ (fun d => (cyclotomic d ℤ).resultant
      (integralPoly n (denominator n))) hu).symm
  have hl0 : (lower n).natAbs ≠ 0 := by
    intro hh
    simp [hh] at hl
  have hd : ¬ p ∣ ((cyclotomic n ℤ).resultant
      (integralPoly n (denominator n))).natAbs := by
    simpa only [Int.natCast_dvd] using ht
  rw [he, Int.natAbs_mul,
    Nat.factorization_mul (Int.natAbs_ne_zero.mpr (nonzero_actual_resultant n n hn hn)) hl0,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hd, zero_add]
  exact hl

theorem symmetric_of_no_lift (hm : 3 ≤ m) (ho : Odd m) (hp : p.Prime) (hc : p.Coprime m)
    {s : ℕ} (hs : 0 < s) (hkill : ∀ r : ℕ, r.Prime → r ∣ m → r ∣ p^s-1)
    (hcut : ∀ r : ℕ, r.Prime → r ∣ m → ¬ r^(m.factorization r + 1) ∣ p^s-1)
    (hl : Odd ((lower (m^2)).natAbs.factorization p)) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) := by
  apply (OddSquare.galois_iff hm).mpr
  apply discr_not_isSquare_of_odd_conductorProduct (pow_two m) ho
    (survive (Nat.one_lt_pow (by decide) (by omega)) _ hl)
  intro hr
  obtain ⟨r, hrp, hrm, hd⟩ := some_lift (by omega) ho hp hc hr hs hkill
  exact hcut r hrp hrm hd

/-- A single nonlifting odd valuation anywhere in the combined lower
product suffices at every odd prime-power root. -/
theorem symmetric_prime_power {q a : ℕ} (hq : q.Prime) (ho : Odd q)
    (ha : 0 < a) (hp : p.Prime) (hcut : ¬ p^(q-1) ≡ 1 [MOD q^(a+1)])
    (hl : Odd ((lower ((q^a)^2)).natAbs.factorization p)) :
    Nonempty ((truncatedLog ((q^a)^2)).Gal ≃* Equiv.Perm (Fin ((q^a)^2))) := by
  have hm : 3 ≤ q^a := by
    have := hq.one_lt
    have := Nat.le_self_pow ha.ne' q
    rw [Nat.odd_iff] at ho
    omega
  apply (OddSquare.galois_iff hm).mpr
  exact discr_not_isSquare_of_odd_conductorProduct (pow_two _) ho.pow
    (survive (Nat.one_lt_pow (by decide) (by omega))
      (fun hr => hcut (prime_power_lift hq ho ha hp hr)) hl)

end Yamamura.Research.FullSquareFibre
