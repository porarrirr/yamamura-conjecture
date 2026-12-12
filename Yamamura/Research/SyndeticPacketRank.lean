module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Compactness.Compact

public section

namespace Yamamura.SyndeticPacketRank
open Finset

/-- The inverse residue makes the full geometric sum equal to a negative
inverse, independently of the size of the degree. -/
theorem inverse_geometric {K : Type*} [Field K] (a : K) (n : ℕ)
    (ha : a ≠ 0) (h1 : a ≠ 1) (hn : a^n=a⁻¹) :
    (∑ j ∈ range n, a^j) = -a⁻¹ := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr h1)
  rw [geom_sum_mul, hn]
  field_simp
  ring

/-- A complete period of a packet has positive character at the full probe:
the relevant geometric sum is exactly one. -/
theorem geometric_period_one {K : Type*} [Field K] (a : K) (n : ℕ)
    (h1 : a ≠ 1) (hn : a^n=a) : (∑ j ∈ range n, a^j) = 1 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr h1)
  rw [geom_sum_mul, hn, one_mul]

/-- A telescoping product of two geometric sums, with the second base
advanced by the length of the first. -/
theorem geometric_group {K : Type*} [Field K] (a : K) (m n : ℕ)
    (h1 : a≠1) :
    (∑ j ∈ range m, a^j) * (∑ j ∈ range n, (a^m)^j) =
      (∑ j ∈ range (m*n), a^j) := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr h1)
  calc
    _ = (∑ j ∈ range n, (a^m)^j) * ((∑ j ∈ range m, a^j) * (a-1)) := by ac_rfl
    _ = _ := by rw [geom_sum_mul, geom_sum_mul, ← pow_mul, geom_sum_mul]

/-- Exact grouping of any number of consecutive prime-power layers. -/
theorem packet_geom_product {K : Type*} [Field K] (a : K) (q L : ℕ)
    (h1 : a≠1) :
    (∏ i ∈ range L, ∑ j ∈ range q, (a^(q^i))^j) =
      (∑ j ∈ range (q^L), a^j) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.prod_range_succ, ih, geometric_group _ _ _ h1, pow_succ]

/-- A full-coordinate row vanishing on all prefix packets augments any
dual basis on the prefix, even if its other rows' full entries are unknown. -/
theorem augment_rank {r : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (P : Fin r → V) (D : V) (f : Fin r → V →ₗ[ZMod 2] ZMod 2)
    (g : V →ₗ[ZMod 2] ZMod 2)
    (hP : ∀ i j, f i (P j) = if j=i then 1 else 0)
    (hg : ∀ i, g (P i)=0) (hD : g D=1)
    (a : Fin r → ZMod 2) (b : ZMod 2)
    (h : (∑ i, a i • P i) + b • D = 0) : b=0 ∧ ∀ i, a i=0 := by
  have hb := congrArg g h
  simp [map_sum, hg, hD, smul_eq_mul] at hb
  refine ⟨hb, fun i => ?_⟩
  have hi := congrArg (f i) h
  simpa [map_sum, hP, hb, smul_eq_mul, mul_ite, Finset.sum_ite_eq'] using hi

/-- Discarding the unfavorable side of one quadratic exceptional character
loses at most the one direction transverse to its affine hyperplane. -/
theorem kernel_supports_favorable_span {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (f : V →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) (x₀ : V) (h₀ : f x₀=c) :
    LinearMap.ker f ≤ Submodule.span (ZMod 2) {x : V | f x = c} := by
  intro x hx
  have hz : f x=0 := LinearMap.mem_ker.mp hx
  have h1 : x+x₀ ∈ Submodule.span (ZMod 2) {x : V | f x = c} := by
    apply Submodule.subset_span
    change f (x+x₀)=c
    simp [hz,h₀]
  have h2 : x₀ ∈ Submodule.span (ZMod 2) {x : V | f x = c} :=
    Submodule.subset_span h₀
  simpa using Submodule.sub_mem _ h1 h2

/-- The finite-subcover step of syndetic recurrence: pointwise reachability
of an open set from a compact orbit gives a uniform bound on forward gaps. -/
theorem bounded_return_of_compact_cover {X : Type*} [TopologicalSpace X]
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U)
    (T : ℕ → X → X) (hT : ∀ i, Continuous (T i))
    (hit : ∀ x ∈ K, ∃ j, T j x ∈ U)
    (O : ℕ → X) (hO : ∀ t, O t ∈ K) (hop : ∀ t j, T j (O t) = O (t+j)) :
    ∃ B : ℕ, ∀ t, ∃ j≤B, O (t+j) ∈ U := by
  have hc : K ⊆ ⋃ j, (T j) ⁻¹' U := by
    intro x hx
    obtain ⟨j,hj⟩ := hit x hx
    exact Set.mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover
    (fun j => (T j) ⁻¹' U) (fun j => hU.preimage (hT j)) hc
  refine ⟨F.sup id, fun t => ?_⟩
  have ht : O t ∈ ⋃ j ∈ F, (T j) ⁻¹' U := hF (hO t)
  obtain ⟨j,hj,hju⟩ : ∃ j∈F, T j (O t) ∈ U := by simpa only [Set.mem_iUnion, Set.mem_preimage, exists_prop] using ht
  exact ⟨j, Finset.le_sup (f:=id) hj, hop t j ▸ hju⟩

/-- Kernel-computable modular exponentiation with a sufficient fuel bound for
every exponent in both finite anchors. -/
def powModFuel (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | f+1, e => if e=0 then 1%m else
      (powModFuel b m f (e/2)^2 * b^(e%2))%m

theorem powModFuel_correct (b m f e : ℕ) (h : e<2^f) :
    powModFuel b m f e = b^e%m := by
  induction f generalizing e with
  | zero =>
    have he : e=0 := by simpa using h
    subst e
    rfl
  | succ f ih =>
    by_cases he : e=0
    · subst e
      simp [powModFuel]
    have hf : e/2<2^f := by
      rw [pow_succ] at h
      omega
    rw [powModFuel, ite_eq_right he, ih _ hf]
    calc
      _ = (((b^(e/2)%m)^2%m) * b^(e%2))%m := (Nat.mod_mul_mod ..).symm
      _ = _ := by
        rw [← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add,
          show e/2 * 2 + e%2 = e by omega]

def pm (b e m : ℕ) : ℕ := powModFuel b m 128 e

def geomAt (n p a : ℕ) : ℕ :=
  if a=1 then n%p else
    (pm a n p + p - 1) * pm ((a+p-1)%p) (p-2) p % p

def checkRow (q n p P mask : ℕ) : Bool :=
  2*P < n && n < 3*P && n < p*P && n < 2^128 && p < 2^128 &&
  (((List.range 5).all fun j =>
    let x := if j=4 then geomAt n p (p-2)
             else geomAt q p (pm (p-2) (q^j) p)
    pm x ((p-1)/2) p == (if mask.testBit j then p-1 else 1)))

def parity5 (m : ℕ) : Bool :=
  (List.range 5).foldl (fun acc j => Bool.xor acc (m.testBit j)) false

def full5 (rows : List ℕ) : Bool :=
  (List.range 31).all fun w => rows.any fun m => parity5 (m &&& (w+1))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem check_anchor_31 :
    checkRow 31 6990130449 11 2357947691 16 &&
    checkRow 31 6990130449 2796052261 2796052261 17 &&
    checkRow 31 6990130449 2796052549 2796052549 3 &&
    checkRow 31 6990130449 2796053149 2796053149 12 &&
    checkRow 31 6990130449 2796053639 2796053639 8 &&
    full5 [16,17,3,12,8] = true := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem check_anchor_233 :
    checkRow 233 262421748403277758595689 59 104972647676132430295979 16 &&
    checkRow 233 262421748403277758595689 104968699361311103438509 104968699361311103438509 4 &&
    checkRow 233 262421748403277758595689 104968699361311103438821 104968699361311103438821 29 &&
    checkRow 233 262421748403277758595689 104968699361311103438951 104968699361311103438951 6 &&
    checkRow 233 262421748403277758595689 104968699361311103442301 104968699361311103442301 7 &&
    full5 [16,4,29,6,7] = true := by decide

theorem anchor_alignment_and_orders :
    (31 : ℕ)%5=1 ∧ (233 : ℕ)%29=1 ∧ (9 : ℕ)^5%11=1 ∧
    (57 : ℕ)^29%59=1 ∧ 6990130449%5=4 ∧ 262421748403277758595689%29=28 ∧
    6*2^32 < (4*6990130449 : ℕ) ∧ 4*6990130449 < (7*2^32 : ℕ) ∧
    6*2^77 < (4*262421748403277758595689 : ℕ) ∧
      4*262421748403277758595689 < (7*2^77 : ℕ) ∧
    (11 : ℕ)^9=2357947691 ∧ (59 : ℕ)^13=104972647676132430295979 := by decide

end Yamamura.SyndeticPacketRank
