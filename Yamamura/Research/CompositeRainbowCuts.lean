module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Factorization.Basic
public import Yamamura.Research.TruncatedLogConductorProduct

/-! # Distinct shared-valuation labels from a nonsingular sign minor

The first step is an existence form of Cauchy-Binet: a nonsingular
sum of outer products has a square nonsingular subfamily on *both*
sides simultaneously. The second step expands even supports about
arbitrary marked centres, allowing hyperedges of unbounded size.
-/

public section

namespace Yamamura.Research.CompositeRainbowCuts
open Matrix Finset

abbrev Bit := ZMod 2

variable {I P : Type*} [DecidableEq I] [Fintype I]

/-- Leibniz expansion, grouped by choices of one summand per column. -/
theorem det_sum_choices (a : I → P → I → Bit) (t : I → Finset P) :
    (Matrix.of fun i j => ∑ p ∈ t j, a j p i).det =
      ∑ f ∈ Fintype.piFinset t, (Matrix.of fun i j => a j (f j) i).det := by
  simp only [Matrix.det_apply', Matrix.of_apply, Finset.prod_univ_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- A minor of a sum of rank-one contributions, transposed so that
the incidence vectors are columns. -/
def observed (x y : P → I → Bit) (s : Finset P) : Matrix I I Bit :=
  Matrix.of fun i j => ∑ p ∈ s, y p j * x p i

def selected (x : P → I → Bit) (f : I → P) : Matrix I I Bit :=
  Matrix.of fun i j => x (f j) i

private def term (x y : P → I → Bit) (f : I → P) : Bit :=
  (Matrix.of fun i j => y (f j) j * x (f j) i).det

private theorem term_sum (x y : P → I → Bit) (s : Finset P) :
    (observed x y s).det =
      ∑ f ∈ Fintype.piFinset (fun _ : I => s), term x y f :=
  det_sum_choices (fun j p i => y p j * x p i) _

private theorem term_injective {x y : P → I → Bit} {f : I → P}
    (h : term x y f ≠ 0) : Function.Injective f := by
  intro i j hij
  by_contra hn
  apply h
  change (Matrix.of fun i j => y (f j) j * selected x f i j).det = 0
  rw [Matrix.det_mul_row (fun j => y (f j) j) (selected x f),
    Matrix.det_zero_of_column_eq hn (M := selected x f) (by
      intro k
      simp [selected, hij]), mul_zero]

/-- Existence form of Cauchy-Binet, proved by grouping column choices
by image. It is essential that the two certificates use the *same* f. -/
theorem joint_minor (x y : P → I → Bit) (s : Finset P)
    (h : (observed x y s).det ≠ 0) :
    ∃ f : I → P, Function.Injective f ∧ (∀ i, f i ∈ s) ∧
      (selected x f).det ≠ 0 ∧ (selected y f).det ≠ 0 := by
  classical
  let choices := Fintype.piFinset (fun _ : I => s)
  let lab (f : I → P) := univ.image f
  have hsum : ∑ U ∈ choices.image lab, ∑ f ∈ choices with lab f = U, term x y f ≠ 0 := by
    rw [Finset.sum_fiberwise_of_maps_to (g := lab)
      (fun f hf => Finset.mem_image_of_mem lab hf)]
    rwa [← term_sum]
  obtain ⟨U, _, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨f, hf, hf'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
  obtain ⟨hfs, hfU⟩ := Finset.mem_filter.mp hf
  have hinj := term_injective hf'
  have hm : ∀ i, f i ∈ s := Fintype.mem_piFinset.mp hfs
  have hsub : U ⊆ s := by
    rw [← hfU]
    exact image_subset_iff.mpr fun i _ => hm i
  have hsmall : (observed x y U).det ≠ 0 := by
    rw [term_sum]
    rw [← Finset.sum_subset (s₁ := choices.filter (fun g => lab g = U)) _ _]
    · exact hU
    · intro g hg
      have hgu := (Finset.mem_filter.mp hg).2
      exact Fintype.mem_piFinset.mpr fun i => hgu ▸ Finset.mem_image_of_mem g (mem_univ i)
    · intro g hg hng
      by_contra hterm
      have hgi := term_injective hterm
      have hgm : ∀ i, g i ∈ U := Fintype.mem_piFinset.mp hg
      apply hng
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hsub (hgm i), ?_⟩
      refine Finset.eq_of_subset_of_card_le
        (image_subset_iff.mpr fun i _ => hgm i) ?_
      rw [← hfU]
      simp only [lab, card_image_of_injective _ hinj, card_image_of_injective _ hgi, le_refl]
  have heq : observed x y U = selected x f * (selected y f)ᵀ := by
    ext i j
    rw [← hfU, Matrix.mul_apply]
    simp only [observed, selected, lab, Matrix.of_apply, Matrix.transpose_apply]
    rw [Finset.sum_image hinj.injOn]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [heq, Matrix.det_mul, Matrix.det_transpose] at hsmall
  exact ⟨f, hinj, hm, (mul_ne_zero_iff.mp hsmall).1, (mul_ne_zero_iff.mp hsmall).2⟩

/-- Root-deleted incidence columns. The root none represents all
unselected packets, with their *sum modulo two*, not just presence. -/
def edge (a b : Option I) (i : I) : Bit :=
  (if b = some i then 1 else 0) - (if a = some i then 1 else 0)

def edges (a b : I → Option I) : Matrix I I Bit :=
  Matrix.of fun i j => edge (a j) (b j) i

/-- Any balanced column expands as a star. In particular this works
when more than two packets have odd valuation at the same prime. -/
theorem star_sum (x : Option I → Bit) (h : ∑ v, x v = 0)
    (a : Option I) (i : I) :
    (∑ v, x v * edge a v i) = x (some i) := by
  simp only [edge, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h,
    zero_mul, sub_zero]
  simp [mul_ite]

/-- Retain all chosen labels; select one edge of each star so that
the root-deleted incidence determinant is nonzero. -/
theorem select_edges (x : I → Option I → Bit)
    (hzero : ∀ j, ∑ v, x j v = 0)
    (hdet : (Matrix.of fun i j => x j (some i)).det ≠ 0)
    (a : I → Option I) :
    ∃ b : I → Option I, (∀ j, x j (b j) ≠ 0) ∧ (edges a b).det ≠ 0 := by
  let c (j : I) (v : Option I) (i : I) := x j v * edge (a j) v i
  have hc : (Matrix.of fun i j => ∑ v, c j v i).det ≠ 0 := by
    simpa only [c, star_sum _ (hzero _) ] using hdet
  rw [det_sum_choices c (fun _ => univ)] at hc
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  change (Matrix.of fun i j => x j (b j) * edges a b i j).det ≠ 0 at hb
  rw [Matrix.det_mul_row (fun j => x j (b j)) (edges a b)] at hb
  exact ⟨b, fun j => Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).1 j (mem_univ _),
    (mul_ne_zero_iff.mp hb).2⟩

/-- The chosen edges meet every nonempty cut away from the root.
In particular they form a tree: there are exactly |I| edges on
|I|+1 vertices, and every vertex is connected to the root. -/
theorem every_cut {a b : I → Option I} (h : (edges a b).det ≠ 0)
    (w : Option I → Bit) (hr : w none = 0) (hw : ∃ i, w (some i) ≠ 0) :
    ∃ j, w (a j) ≠ w (b j) := by
  have he (v : Option I) :
      (∑ i, (if v = some i then (1 : Bit) else 0) * w (some i)) = w v := by
    cases v <;> simp [hr, ite_mul]
  by_contra hall
  have hsame : ∀ j, w (a j) = w (b j) := not_exists_not.mp hall
  have hzero : (edges a b)ᵀ *ᵥ (fun i => w (some i)) = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, edges, Matrix.of_apply,
      edge, sub_mul, Finset.sum_sub_distrib, he, hsame, sub_self, Pi.zero_apply]
  obtain ⟨i, hi⟩ := hw
  exact hi (congrFun (Matrix.eq_zero_of_mulVec_eq_zero
    (by rwa [Matrix.det_transpose]) hzero) i)

/-- The raw and contracted odd-depth rows, with no restriction on the
number of packets met by a prime or on the depth of a contact. -/
def incidence (r : Option I → ℕ) (p : ℕ) (v : Option I) : Bit :=
  ((r v).factorization p : Bit)

def low (r : Option I → ℕ) (p : ℕ) (i : I) : Bit := incidence r p (some i)

omit [DecidableEq I] [Fintype I] in
theorem incidence_odd (r : Option I → ℕ) (p : ℕ) (v : Option I) :
    incidence r p v ≠ 0 ↔ Odd ((r v).factorization p) := by
  rw [incidence, Ne, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd]

omit [DecidableEq I] in
theorem balanced_of_even {r : Option I → ℕ} (hr : ∀ v, r v ≠ 0) {p : ℕ}
    (hp : Even ((∏ v, r v).factorization p)) : ∑ v, incidence r p v = 0 := by
  unfold incidence
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd,
    ← Nat.factorization_prod_apply (fun v _ => hr v)]
  exact hp

/-- Each i selects a distinct prime, incident to two distinct buckets,
one of them not the root. All three minors use the same prime labels. -/
def LinkedTree (r : Option I → ℕ) (y : ℕ → I → Bit) (s : Finset ℕ) : Prop :=
  ∃ (f : I → ℕ) (a : I → I) (b : I → Option I),
    Function.Injective f ∧ (∀ i, f i ∈ s ∧ (f i).Prime) ∧
    (selected (low r) f).det ≠ 0 ∧ (selected y f).det ≠ 0 ∧
    (∀ i, some (a i) ≠ b i ∧ Odd ((r (some (a i))).factorization (f i)) ∧
      Odd ((r (b i)).factorization (f i))) ∧
    (edges (fun i => some (a i)) b).det ≠ 0

/-- Odd-depth hyperedges cannot be counted as several distinct primes:
the simultaneous-minor step selects distinct labels before choosing
one edge from each balanced column. -/
theorem linked_tree_of_even (r : Option I → ℕ) (y : ℕ → I → Bit) (s : Finset ℕ)
    (hr : ∀ v, r v ≠ 0) (h : (observed (low r) y s).det ≠ 0)
    (heven : ∀ p ∈ s, Even ((∏ v, r v).factorization p)) : LinkedTree r y s := by
  obtain ⟨f, hf, hfs, hx, hy⟩ := joint_minor (low r) y s h
  have hmarked (j : I) : ∃ i, incidence r (f j) (some i) ≠ 0 := by
    by_contra hall
    exact hx (Matrix.det_eq_zero_of_column_eq_zero j (not_exists_not.mp hall))
  choose a ha using hmarked
  obtain ⟨b, hb, hdet⟩ := select_edges (fun j => incidence r (f j))
    (fun j => balanced_of_even hr (heven (f j) (hfs j))) hx (fun j => some (a j))
  refine ⟨f, a, b, hf, fun j => ⟨hfs j, ?_⟩, hx, hy, fun j => ⟨?_,
    (incidence_odd ..).mp (ha j), (incidence_odd ..).mp (hb j)⟩, hdet⟩
  · by_contra hnp
    apply ha j
    simp [incidence, Nat.factorization_eq_zero_of_not_prime _ hnp]
  · intro hsame
    apply hdet
    exact Matrix.det_eq_zero_of_column_eq_zero j (by
      intro k
      simp [edges, edge, ← hsame])

/-- A negative test for the tree suffices to obtain an odd prime row,
not just a nonsquare of one packet. -/
theorem odd_of_no_linked_tree (r : Option I → ℕ) (y : ℕ → I → Bit) (s : Finset ℕ)
    (hr : ∀ v, r v ≠ 0) (h : (observed (low r) y s).det ≠ 0)
    (hno : ¬ LinkedTree r y s) :
    ∃ p ∈ s, p.Prime ∧ Odd ((∏ v, r v).factorization p) := by
  by_contra hall
  apply hno
  apply linked_tree_of_even r y s hr h
  intro p hp
  by_contra hodd
  have hprime : p.Prime := by
    by_contra hnp
    exact hodd (by simp [Nat.factorization_eq_zero_of_not_prime _ hnp])
  exact hall ⟨p, hp, hprime, Nat.not_even_iff_odd.mp hodd⟩

/-- In particular, a character can be the binary sign of the q-free
unit at a probe q. Only additivity under multiplication is needed. -/
def IsSign (c : ℕ → Bit) : Prop :=
  c 1 = 0 ∧ ∀ u v, u ≠ 0 → v ≠ 0 → c (u*v) = c u + c v

theorem sign_sum {c : ℕ → Bit} (hc : IsSign c) {u : ℕ} (hu : u ≠ 0)
    {s : Finset ℕ} (hs : u.primeFactors ⊆ s) :
    c u = ∑ p ∈ s, c p * (u.factorization p : Bit) := by
  have hpow (p : ℕ) (hp : p ≠ 0) (k : ℕ) : c (p^k) = c p * (k : Bit) := by
    induction k with
    | zero => simp [hc.1]
    | succ k ih =>
      rw [pow_succ, hc.2 _ _ (pow_ne_zero _ hp) hp, ih, Nat.cast_succ, mul_add, mul_one]
  have hprod (T : Finset ℕ) (hT : T ⊆ u.primeFactors) :
      c (∏ p ∈ T, p ^ u.factorization p) = ∑ p ∈ T, c p * (u.factorization p : Bit) := by
    induction T using Finset.induction_on with
    | empty => simp [hc.1]
    | @insert p t hpt ih =>
      obtain ⟨hp, ht⟩ := insert_subset_iff.mp hT
      have hn := (Nat.prime_of_mem_primeFactors hp).ne_zero
      have ht' : ∏ a ∈ t, a ^ u.factorization a ≠ 0 :=
        prod_ne_zero_iff.mpr fun a ha =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (ht ha)).ne_zero
      rw [prod_insert hpt, sum_insert hpt, hc.2 _ _ (pow_ne_zero _ hn) ht',
        hpow p hn, ih ht]
  have hself := hprod u.primeFactors (Subset.refl _)
  rw [← Nat.prod_primeFactors_pow_factorization hu] at hself
  refine hself.trans (Finset.sum_subset hs ?_)
  intro p _ hnot
  have hz : u.factorization p = 0 := by
    by_cases hp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd fun hdiv =>
        hnot (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hu⟩)
    · exact Nat.factorization_eq_zero_of_not_prime _ hp
  rw [hz, Nat.cast_zero, mul_zero]

/-- A character minor on the *values* of the selected packets. -/
def signMinor (r : Option I → ℕ) (c : I → ℕ → Bit) : Matrix I I Bit :=
  Matrix.of fun i j => c j (r (some i))

def labels (c : I → ℕ → Bit) (p : ℕ) (j : I) : Bit := c j p

/-- No need to add prime factors occurring only on the omitted side. -/
def support (r : Option I → ℕ) : Finset ℕ := (∏ i, r (some i)).primeFactors

omit [DecidableEq I] in
theorem signMinor_eq (r : Option I → ℕ) (c : I → ℕ → Bit) (hr : ∀ v, r v ≠ 0)
    (hc : ∀ j, IsSign (c j)) :
    signMinor r c = observed (low r) (labels c) (support r) := by
  ext i j
  exact sign_sum (hc j) (hr (some i)) (Nat.primeFactors_mono
    (Finset.dvd_prod_of_mem (fun a => r (some a)) (mem_univ i))
    (prod_ne_zero_iff.mpr (fun a _ => hr (some a))))

/-- An odd aggregate valuation in the contracted root is a real odd
valuation in at least one of the original omitted packets. -/
theorem untie {D : Type*} {T : Finset D} {R : D → ℕ} {p : ℕ}
    (h : Odd ((∏ d ∈ T, R d).factorization p)) :
    ∃ d ∈ T, Odd ((R d).factorization p) := by
  have hn : ∏ d ∈ T, R d ≠ 0 := by
    intro hz
    simp [hz] at h
  rw [Nat.factorization_prod_apply (prod_ne_zero_iff.mp hn)] at h
  by_contra hall
  apply Nat.not_even_iff_odd.mpr h
  exact Finset.sum_induction _ _ (fun _ _ ha hb => Even.add ha hb) Even.zero
    (fun d hd => by
      by_contra he
      exact hall ⟨d, hd, Nat.not_even_iff_odd.mp he⟩)

open Polynomial ClearedTruncatedLog TruncatedLogConductorProduct

noncomputable def packet (n d : ℕ) : ℕ :=
  ((cyclotomic d ℤ).resultant (integralPoly n (denominator n))).natAbs

/-- K can contain arbitrary nontrivial divisors, including prime
powers and indices with multiple prime factors. -/
noncomputable def buckets (n : ℕ) (K : Finset ℕ) (v : Option K) : ℕ :=
  v.elim (∏ d ∈ (n.divisors.erase 1) \ K, packet n d) (fun i => packet n i.val)

theorem buckets_prod {n : ℕ} {K : Finset ℕ} (hK : K ⊆ n.divisors.erase 1) :
    (∏ v, buckets n K v) = (conductorProduct n).natAbs := by
  rw [Fintype.prod_option, conductorProduct, Int.natAbs_prod]
  change (∏ d ∈ (n.divisors.erase 1) \ K, packet n d) * (∏ i : K, packet n i.val) =
    ∏ d ∈ n.divisors.erase 1, packet n d
  rw [Finset.prod_coe_sort K (packet n), Finset.prod_sdiff hK]

theorem root_witness {n p : ℕ} {K : Finset ℕ}
    (hp : Odd ((buckets n K none).factorization p)) :
    ∃ d ∈ (n.divisors.erase 1) \ K, Odd ((packet n d).factorization p) :=
  untie hp

/-- Output the actual odd rational prime label from the selected
support when the tree obstruction is impossible. -/
theorem odd_actual_of_no_tree {n : ℕ} {K : Finset ℕ} (hK : K ⊆ n.divisors.erase 1)
    (hn : conductorProduct n ≠ 0) (c : K → ℕ → Bit) (hc : ∀ j, IsSign (c j))
    (hdet : (signMinor (buckets n K) c).det ≠ 0)
    (hno : ¬ LinkedTree (buckets n K) (labels c) (support (buckets n K))) :
    ∃ p ∈ support (buckets n K), p.Prime ∧
      Odd ((conductorProduct n).natAbs.factorization p) := by
  have hr : ∀ v, buckets n K v ≠ 0 := by
    have hp : (∏ v, buckets n K v) ≠ 0 :=
      (buckets_prod hK).symm ▸ (Int.natAbs_ne_zero.mpr hn)
    exact fun v => Finset.prod_ne_zero_iff.mp hp v (mem_univ _)
  rw [signMinor_eq _ _ hr hc] at hdet
  rw [← buckets_prod hK]
  exact odd_of_no_linked_tree _ _ _ hr hdet hno

/-- The endpoint for the fixed truncated logarithm. No rank or tree
nonexistence claim is assumed to hold uniformly. -/
theorem discr_not_isSquare_of_no_tree {n m : ℕ} (hnm : n = m*m) (hm : Odd m)
    {K : Finset ℕ} (hK : K ⊆ n.divisors.erase 1)
    (hn : conductorProduct n ≠ 0) (c : K → ℕ → Bit) (hc : ∀ j, IsSign (c j))
    (hdet : (signMinor (buckets n K) c).det ≠ 0)
    (hno : ¬ LinkedTree (buckets n K) (labels c) (support (buckets n K))) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  obtain ⟨p, _, _, hp⟩ := odd_actual_of_no_tree hK hn c hc hdet hno
  exact discr_not_isSquare_of_odd_conductorProduct (p := p) hnm hm hp

end Yamamura.Research.CompositeRainbowCuts
