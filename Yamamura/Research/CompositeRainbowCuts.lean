module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Factorization.Basic
public import Yamamura.Research.ActualBinaryResultant
public import Yamamura.Research.TruncatedLogConductorProduct

/-! # Distinct shared-valuation labels from a nonsingular sign minor

The rooted forest argument originates in the paper note of #406.
Here it is formalized for the contracted root and then extended
to a quantitative rank-minus-capacity bound without assuming that
the product is a square or the sign matrix nonsingular.

The first step is an existence form of Cauchy-Binet: a nonsingular
sum of outer products has a square nonsingular subfamily on *both*
sides simultaneously. The second step expands even supports about
arbitrary marked centres, allowing hyperedges of unbounded size.
-/

@[expose] public section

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

section Defect
variable {J : Type*} [DecidableEq J] [Fintype J]


/-- Rank compression for the same prime labels on both sides. -/
theorem rank_compress (M : Matrix I I Bit) :
    ∃ A B : Matrix (Fin M.rank) I Bit, A * M * Bᵀ = 1 := by
  obtain ⟨V, U, e, _, _, h⟩ := M.exists_rank_normal_form
  let j (i : Fin M.rank) : I := e.symm (.inl i)
  refine ⟨V.submatrix j id, (U.submatrix id j)ᵀ, ?_⟩
  have hj : (V * M * U).submatrix j j = 1 := by
    rw [h]
    ext i k
    simp only [j, Matrix.submatrix_apply, Equiv.apply_symm_apply, fromBlocks_apply₁₁]
  rw [Matrix.submatrix_mul _ _ j id j Function.bijective_id,
    Matrix.submatrix_mul _ _ j id id Function.bijective_id,
    Matrix.submatrix_id_id] at hj
  rwa [Matrix.transpose_transpose]

private def cols (x : ℕ → I → Bit) (s : Finset ℕ) : Matrix I s Bit :=
  Matrix.of fun i p => x p i

omit [DecidableEq I] [Fintype I] in
private theorem observed_prod (x y : ℕ → I → Bit) (s : Finset ℕ) :
    observed x y s = cols x s * (cols y s)ᵀ := by
  ext i j
  simp only [observed, cols, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_coe_sort s (fun p => x p i * y p j)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem observed_project (x y : ℕ → I → Bit) (s : Finset ℕ) (A B : Matrix J I Bit) :
    observed (fun p => A *ᵥ x p) (fun p => B *ᵥ y p) s = A * observed x y s * Bᵀ := by
  rw [observed_prod, observed_prod]
  change (A * cols x s) * (B * cols y s)ᵀ = _
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
private theorem independent_of_project {x : J → I → Bit} {A : Matrix J I Bit}
    (h : (Matrix.of fun i j => (A *ᵥ x j) i).det ≠ 0) : LinearIndependent Bit x := by
  exact LinearIndependent.of_comp A.mulVecLin (Matrix.linearIndependent_cols_of_det_ne_zero h)

/-- Edges for a possibly singular observed matrix. The projection
need not select rows, so none of the original vertices is lost. -/
theorem projected_forest (A : Matrix J I Bit) (x : J → Option I → Bit)
    (hzero : ∀ j, ∑ v, x j v = 0)
    (hdet : (Matrix.of fun i j => (A *ᵥ (fun u => x j (some u))) i).det ≠ 0)
    (a : J → Option I) :
    ∃ b : J → Option I, (∀ j, x j (b j) ≠ 0) ∧
      LinearIndependent Bit (fun j => edge (a j) (b j)) := by
  have hstar (j : J) :
      (∑ v, x j v • edge (a j) v) = (fun u => x j (some u)) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact star_sum _ (hzero j) _ _
  let c (j : J) (v : Option I) (i : J) := x j v * (A *ᵥ edge (a j) v) i
  have hcol (i j : J) : ∑ v, c j v i = (A *ᵥ (fun u => x j (some u))) i := by
    rw [← hstar j, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
  have hc : (Matrix.of fun i j => ∑ v, c j v i).det ≠ 0 := by
    simpa only [hcol] using hdet
  rw [det_sum_choices c (fun _ => univ)] at hc
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  let U := Matrix.of fun i j => (A *ᵥ edge (a j) (b j)) i
  change (Matrix.of fun i j => x j (b j) * U i j).det ≠ 0 at hb
  rw [Matrix.det_mul_row (fun j => x j (b j)) U] at hb
  exact ⟨b, fun j => Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).1 j (mem_univ _),
    independent_of_project (A := A) (mul_ne_zero_iff.mp hb).2⟩

/-- At an odd total depth the true root column need not balance.
Correct this one coordinate for the expansion only. -/
def corrected (r : Option I → ℕ) (p : ℕ) (v : Option I) : Bit :=
  v.elim (-(∑ i, low r p i)) (low r p)

omit [DecidableEq I] in
theorem corrected_sum (r : Option I → ℕ) (p : ℕ) : ∑ v, corrected r p v = 0 := by
  rw [Fintype.sum_option]
  exact neg_add_cancel _

omit [DecidableEq I] in
theorem corrected_of_even {r : Option I → ℕ} (hr : ∀ v, r v ≠ 0) {p : ℕ}
    (he : Even ((∏ v, r v).factorization p)) : corrected r p = incidence r p := by
  have hb := balanced_of_even hr he
  rw [Fintype.sum_option] at hb
  funext v
  cases v with
  | none => exact (eq_neg_of_add_eq_zero_left hb).symm
  | some => rfl

/-- A genuine edge. The root coordinate means odd *aggregate*
omitted valuation, never mere support in an omitted packet. -/
def Genuine (r : Option I → ℕ) (p : ℕ) (a b : Option I) : Prop :=
  a ≠ b ∧ Odd ((r a).factorization p) ∧ Odd ((r b).factorization p)

/-- No square or full-rank hypothesis. At the observed rank we can
select independent depth, sign and edge columns using the same
distinct prime labels. Even-total labels give genuine edges; all
odd-total labels are drawn from the artificial root to an actual
odd low vertex. They have distinct endpoints by independence. -/
theorem completed_selection (r : Option I → ℕ) (y : ℕ → I → Bit) (s : Finset ℕ)
    (hr : ∀ v, r v ≠ 0) :
    ∃ (f : Fin (observed (low r) y s).rank → ℕ)
      (a b : Fin (observed (low r) y s).rank → Option I),
      Function.Injective f ∧ (∀ i, f i ∈ s ∧ (f i).Prime) ∧
      LinearIndependent Bit (fun i => low r (f i)) ∧
      LinearIndependent Bit (fun i => y (f i)) ∧
      LinearIndependent Bit (fun i => edge (a i) (b i)) ∧
      (∀ i, Even ((∏ v, r v).factorization (f i)) → Genuine r (f i) (a i) (b i)) ∧
      (∀ i, Odd ((∏ v, r v).factorization (f i)) →
        a i = none ∧ b i ≠ none ∧ Odd ((r (b i)).factorization (f i))) := by
  let J := Fin (observed (low r) y s).rank
  obtain ⟨A, B, hAB⟩ := rank_compress (observed (low r) y s)
  have hd : (observed (fun p => A *ᵥ low r p) (fun p => B *ᵥ y p) s).det ≠ 0 := by
    rw [observed_project, hAB, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨f, hf, hfs, hx, hy⟩ := joint_minor _ _ _ hd
  have hxi : LinearIndependent Bit (fun i => low r (f i)) :=
    independent_of_project (A := A) hx
  have hyi : LinearIndependent Bit (fun i => y (f i)) :=
    independent_of_project (A := B) hy
  have hmarked (j : J) : ∃ i, incidence r (f j) (some i) ≠ 0 := by
    by_contra hall
    exact hxi.ne_zero j (funext (not_exists_not.mp hall))
  choose v hv using hmarked
  let a (j : J) : Option I :=
    if Even ((∏ k, r k).factorization (f j)) then some (v j) else none
  obtain ⟨b, hb, hbi⟩ := projected_forest A (fun j => corrected r (f j))
    (fun j => corrected_sum _ _) hx a
  have hab (i : J) : a i ≠ b i := by
    intro h
    exact hbi.ne_zero i (by simp [edge, h, funext_iff])
  refine ⟨f, a, b, hf, fun i => ⟨hfs i, ?_⟩, hxi, hyi, hbi, ?_, ?_⟩
  · by_contra hnp
    exact hv i (by simp [incidence, Nat.factorization_eq_zero_of_not_prime _ hnp])
  · intro i he
    refine ⟨hab i, (incidence_odd ..).mp ?_, (incidence_odd ..).mp ?_⟩
    · simpa only [a, ite_eq_left he] using hv i
    · rw [← corrected_of_even hr he]
      exact hb i
  · intro i ho
    have ha : a i = none := ite_eq_right (Nat.not_even_iff_odd.mpr ho)
    have hn : b i ≠ none := fun h => hab i (ha.trans h.symm)
    refine ⟨ha, hn, (incidence_odd ..).mp ?_⟩
    have hp := hb i
    cases h : b i with
    | none => exact (hn h).elim
    | some k => rw [h] at hp; exact hp

/-- An unprojected independent genuine forest. No determinant
completion is required here. All three independence requirements
apply to exactly the same labels. Dropping requirements only gives
a safe upper estimate for the capacity. -/
def ForestSize (r : Option I → ℕ) (y : ℕ → I → Bit) (s : Finset ℕ) (k : ℕ) : Prop :=
  ∃ (f : Fin k → ℕ) (a b : Fin k → Option I),
    Function.Injective f ∧
    (∀ i, f i ∈ s ∧ (f i).Prime ∧ Genuine r (f i) (a i) (b i)) ∧
    LinearIndependent Bit (fun i => low r (f i)) ∧
    LinearIndependent Bit (fun i => y (f i)) ∧
    LinearIndependent Bit (fun i => edge (a i) (b i))

/-- k is the maximum number of distinct labels supporting such a forest.
No test of the parity of the full product is made in the definition. -/
noncomputable def capacity (r : Option I → ℕ) (y : ℕ → I → Bit) (s : Finset ℕ) : ℕ := by
  classical
  exact ((Finset.range (s.card + 1)).filter (ForestSize r y s)).sup id

omit [Fintype I] in
theorem capacity_le {r : Option I → ℕ} {y : ℕ → I → Bit} {s : Finset ℕ} {k : ℕ}
    (h : ∀ j, ForestSize r y s j → j ≤ k) : capacity r y s ≤ k := by
  classical
  exact Finset.sup_le fun j hj => h j (Finset.mem_filter.mp hj).2

omit [Fintype I] in
theorem ForestSize.le_capacity {r : Option I → ℕ} {y : ℕ → I → Bit} {s : Finset ℕ}
    {k : ℕ} (h : ForestSize r y s k) : k ≤ capacity r y s := by
  classical
  have hs : k ≤ s.card := by
    obtain ⟨f, _, _, hf, hm, _⟩ := h
    have he := Finset.card_le_card (show univ.image f ⊆ s from
      image_subset_iff.mpr (fun i _ => (hm i).1))
    simpa only [card_image_of_injective _ hf, card_univ, Fintype.card_fin] using he
  exact Finset.le_sup (s := (Finset.range (s.card + 1)).filter (ForestSize r y s))
    (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs), h⟩)

private noncomputable def listFin (T : Finset J) : Fin T.card → J :=
  fun i => ((Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm i).val

omit [DecidableEq J] [Fintype J] in
private theorem listFin_injective (T : Finset J) : Function.Injective (listFin T) :=
  Subtype.val_injective.comp (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm.injective

omit [DecidableEq J] [Fintype J] in
private theorem listFin_mem (T : Finset J) (i : Fin T.card) : listFin T i ∈ T :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm i).property

/-- Quantitative conclusion without a full-rank hypothesis. The
surviving primes have distinct marked low vertices and independent
signs and low columns, simultaneously. -/
theorem defect_witnesses (r : Option I → ℕ) (y : ℕ → I → Bit) (s : Finset ℕ)
    (hr : ∀ v, r v ≠ 0) :
    ∃ (t : ℕ) (g : Fin t → ℕ) (u : Fin t → I),
      (observed (low r) y s).rank ≤ capacity r y s + t ∧
      Function.Injective g ∧ Function.Injective u ∧
      (∀ i, g i ∈ s ∧ (g i).Prime ∧ Odd ((r (some (u i))).factorization (g i)) ∧
        Odd ((∏ v, r v).factorization (g i))) ∧
      LinearIndependent Bit (fun i => low r (g i)) ∧
      LinearIndependent Bit (fun i => y (g i)) := by
  obtain ⟨f, a, b, hf, hfs, hx, hy, he, hg, hd⟩ := completed_selection r y s hr
  let J := Fin (observed (low r) y s).rank
  let balanced (j : J) := Even ((∏ v, r v).factorization (f j))
  let T := univ.filter balanced
  let U := univ.filter fun j => ¬balanced j
  have hsize : ForestSize r y s T.card := by
    let v := listFin T
    have hv : Function.Injective v := listFin_injective T
    refine ⟨f ∘ v, a ∘ v, b ∘ v, hf.comp hv, fun i => ?_, hx.comp v hv,
      hy.comp v hv, he.comp v hv⟩
    exact ⟨(hfs (v i)).1, (hfs (v i)).2, hg (v i) (mem_filter.mp (listFin_mem T i)).2⟩
  have hsum : T.card + U.card = (observed (low r) y s).rank := by
    change (univ.filter balanced).card + (univ.filter fun j => ¬ balanced j).card = _
    rw [Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  let w := listFin U
  have hw : Function.Injective w := listFin_injective U
  have ho (i : Fin U.card) : Odd ((∏ v, r v).factorization (f (w i))) :=
    Nat.not_even_iff_odd.mp (mem_filter.mp (listFin_mem U i)).2
  have hdef (i : Fin U.card) := hd (w i) (ho i)
  choose u hu using fun i => Option.ne_none_iff_exists.mp (hdef i).2.1
  refine ⟨U.card, f ∘ w, u, ?_, hf.comp hw, ?_, ?_, hx.comp w hw, hy.comp w hw⟩
  · exact hsum.ge.trans (Nat.add_le_add_right hsize.le_capacity _)
  · intro i j hij
    apply hw
    apply he.injective
    simp only [(hdef i).1, (hdef j).1, ← hu i, ← hu j, hij]
  · intro i
    refine ⟨(hfs (w i)).1, (hfs (w i)).2, ?_, ho i⟩
    rw [hu i]
    exact (hdef i).2.2

/-- Remove an arbitrary finite bank before using the actual sign
matrix. There is no requirement that it be an initial prime segment. -/
def residualMinor (r : Option I → ℕ) (c : I → ℕ → Bit) (D : Finset ℕ) : Matrix I I Bit :=
  signMinor r c - observed (low r) (labels c) (support r ∩ D)

omit [DecidableEq I] in
theorem residualMinor_eq (r : Option I → ℕ) (c : I → ℕ → Bit) (D : Finset ℕ)
    (hr : ∀ v, r v ≠ 0) (hc : ∀ j, IsSign (c j)) :
    residualMinor r c D = observed (low r) (labels c) (support r \ D) := by
  rw [residualMinor, signMinor_eq _ _ hr hc, ← Finset.sdiff_inter_self_left (support r) D]
  ext i j
  exact (Finset.sum_sdiff_eq_sub (f := fun p => labels c p j * low r p i)
    (Finset.inter_subset_left (s₁ := support r) (s₂ := D))).symm

/-- Discharge the nonvanishing assumption via the actual binary lemma. -/
theorem all_packets_nonzero (n : ℕ) : conductorProduct n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro d hd
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
  have hp := Nat.pos_of_mem_divisors hmem
  have hdiv := Nat.mem_divisors.mp hmem
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv.2) hdiv.1
  exact nonzero_actual_resultant n d (by omega) (by omega)

/-- For the actual conductor product, the same distinct surviving
primes have independent depth and sign columns and distinct low
conductors with odd incidence. This holds for every rank. -/
theorem actual_defect_witnesses {n : ℕ} {K : Finset ℕ} (hK : K ⊆ n.divisors.erase 1)
    (c : K → ℕ → Bit) (hc : ∀ j, IsSign (c j)) (D : Finset ℕ) :
    ∃ (t : ℕ) (g : Fin t → ℕ) (u : Fin t → K),
      (residualMinor (buckets n K) c D).rank ≤
        capacity (buckets n K) (labels c) (support (buckets n K) \ D) + t ∧
      Function.Injective g ∧ Function.Injective u ∧
      (∀ i, g i ∈ support (buckets n K) \ D ∧ (g i).Prime ∧
        Odd ((packet n (u i)).factorization (g i)) ∧
        Odd ((conductorProduct n).natAbs.factorization (g i))) ∧
      LinearIndependent Bit (fun i => low (buckets n K) (g i)) ∧
      LinearIndependent Bit (fun i => labels c (g i)) := by
  have hr : ∀ v, buckets n K v ≠ 0 := by
    have hp : (∏ v, buckets n K v) ≠ 0 := by
      rw [buckets_prod hK]
      exact Int.natAbs_ne_zero.mpr (all_packets_nonzero n)
    exact fun v => Finset.prod_ne_zero_iff.mp hp v (mem_univ _)
  rw [residualMinor_eq _ _ _ hr hc, ← buckets_prod hK]
  exact defect_witnesses _ _ _ hr

noncomputable def oddLabels (n : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter fun p => Odd ((conductorProduct n).natAbs.factorization p)

/-- No full-rank hypothesis and no assumed upper bound on capacity. -/
theorem actual_defect_bound {n : ℕ} {K : Finset ℕ} (hK : K ⊆ n.divisors.erase 1)
    (c : K → ℕ → Bit) (hc : ∀ j, IsSign (c j)) (D : Finset ℕ) :
    (residualMinor (buckets n K) c D).rank -
      capacity (buckets n K) (labels c) (support (buckets n K) \ D) ≤
      (oddLabels n (support (buckets n K) \ D)).card := by
  obtain ⟨t, g, _, hr, hg, _, hw, _⟩ := actual_defect_witnesses hK c hc D
  apply (Nat.sub_le_iff_le_add'.mpr hr).trans
  have hh : univ.image g ⊆ oddLabels n (support (buckets n K) \ D) :=
    image_subset_iff.mpr fun i _ => mem_filter.mpr ⟨(hw i).1, (hw i).2.2.2⟩
  simpa only [card_image_of_injective _ hg, card_univ, Fintype.card_fin] using
    Finset.card_le_card hh

/-- A strict excess suffices at the odd-square endpoint. -/
theorem discr_not_isSquare_of_rank_excess {n m : ℕ} (hnm : n = m*m) (hm : Odd m)
    {K : Finset ℕ} (hK : K ⊆ n.divisors.erase 1) (c : K → ℕ → Bit)
    (hc : ∀ j, IsSign (c j)) (D : Finset ℕ)
    (h : capacity (buckets n K) (labels c) (support (buckets n K) \ D) <
      (residualMinor (buckets n K) c D).rank) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  have hp := (Nat.sub_pos_of_lt h).trans_le (actual_defect_bound hK c hc D)
  obtain ⟨p, hmem⟩ := Finset.card_pos.mp hp
  exact discr_not_isSquare_of_odd_conductorProduct (p := p) hnm hm (mem_filter.mp hmem).2

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
private theorem subspace_card {w : J → I → Bit} (hw : LinearIndependent Bit w)
    (V : Submodule Bit (I → Bit)) (T : Finset J) (h : ∀ i ∈ T, w i ∈ V) :
    T.card ≤ Module.finrank Bit V := by
  let u : T → V := fun i => ⟨w i, h i i.property⟩
  have hu : LinearIndependent Bit u :=
    LinearIndependent.of_comp V.subtype (hw.comp Subtype.val Subtype.val_injective)
  simpa only [Fintype.card_coe] using hu.fintype_card_le_finrank

/-- A linear upper-bound format: each candidate triple
may be blocked in any one of the three spaces, not necessarily in
the same one for all labels. Overapproximating genuine edges is safe. -/
theorem capacity_le_of_cover (r : Option I → ℕ) (y : ℕ → I → Bit) (s : Finset ℕ)
    (X Y E : Submodule Bit (I → Bit))
    (h : ∀ p ∈ s, p.Prime → ∀ a b, Genuine r p a b →
      low r p ∈ X ∨ y p ∈ Y ∨ edge a b ∈ E) :
    capacity r y s ≤ Module.finrank Bit X + Module.finrank Bit Y + Module.finrank Bit E := by
  classical
  apply capacity_le
  intro j hj
  obtain ⟨f, a, b, _, hm, hx, hy, he⟩ := hj
  let P := univ.filter fun i => low r (f i) ∈ X
  let Q := univ.filter fun i => y (f i) ∈ Y
  let R := univ.filter fun i => edge (a i) (b i) ∈ E
  have hsub : univ ⊆ P ∪ Q ∪ R := by
    intro i _
    obtain ⟨hs, hp, hg⟩ := hm i
    simp only [P, Q, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      or_assoc]
    exact h _ hs hp _ _ hg
  have hp := subspace_card hx X P (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hq := subspace_card hy Y Q (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hr := subspace_card he E R (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hd := Finset.card_le_card hsub
  rw [card_univ, Fintype.card_fin] at hd
  exact hd.trans ((card_union_le (P ∪ Q) R).trans
    (Nat.add_le_add ((card_union_le P Q).trans (Nat.add_le_add hp hq)) hr))

end Defect

end Yamamura.Research.CompositeRainbowCuts
