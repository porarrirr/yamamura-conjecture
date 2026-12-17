module

public import Yamamura.Research.PrimeBandAlignment
public import Yamamura.Research.TranslatedSquareBlocks

/-! # Independent discriminants at consecutive odd composite roots -/

@[expose] public section
namespace Yamamura.Research.IndependentSquareBlocks

open Finset SeedPattern OddSquare TranslatedSquareBlocks

/-- These are consecutive odd offsets in the interval (√N,B], excluding 1. -/
def Column (N B b : ℕ) : Prop := 3 ≤ b ∧ b ≤ B ∧ Odd b ∧ N < b^2

def Row (g : ℕ → Bool) (N B p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ N < p ∧ (∀ D : ℕ, D ∣ N.factorial → jacobiSym D p = 1) ∧
    ∀ b, Column N B b → jacobiSym (seed (b^2)) p = if g b then -1 else 1

private lemma rows (g : ℕ → Bool) (N B : ℕ) : {p | Row g N B p}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p,h,hp,_,hD,hg⟩ :=
    tail_pattern (fun i ↦ g (Nat.sqrt i)) (B^2) (a+N+5) N
  refine ⟨p,⟨hp,by omega,by omega,hD,fun b hb ↦ ?_⟩,by omega⟩
  obtain ⟨hl,hu,_,hn⟩ := hb
  rw [hg _ (by nlinarith) hn (Nat.pow_le_pow_left hu _),Nat.sqrt_eq']

private lemma period (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (B : ℕ) :
    ∃ W : ℕ, B < W ∧ 2 ∣ W ∧ (∀ p ∈ s, p-1 ∣ W) ∧ (∀ b, 0 < b → b ≤ B → b ∣ W) := by
  let Q := ∏ p ∈ s, (p-1)
  have hQ : 0 < Q := prod_pos fun p h ↦ Nat.sub_pos_of_lt (hs p h).one_lt
  let W := 2*(B+1).factorial*Q
  have hW : 0 < W := by unfold W; positivity
  have h : (B+1).factorial ∣ W := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact ⟨W,lt_of_lt_of_le (show B < (B+1).factorial from Nat.self_le_factorial _)
      (Nat.le_of_dvd hW h),dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    fun p hp ↦ dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q ↦ q-1) hp) _,
    fun b hb hu ↦ (Nat.dvd_factorial hb (by omega)).trans h⟩

/-- Realize a sign matrix on a common family of blocks. The j-th block
uses the same rows as all the others. Every offset is a proper divisor
of the corresponding root, so these examples all have composite roots. -/
theorem matrix (N B : ℕ) (g : ℕ → ℕ → Bool) :
    ∃ W : ℕ, B < W ∧ ∀ H T : ℕ, ∃ a k : ℕ, T < a*W ∧
      (∀ j ≤ H, ∀ b, Column N B b → let m := (a+j)*W+b
        Odd m ∧ ¬ m.Prime ∧ ThirdQuarter m ∧ 6*2^k ≤ m^2 ∧ m^2 < 7*2^k) ∧
      ∀ i ≤ B, ∃ p e : ℕ, Row (g i) N B p ∧ p-1 ∣ W ∧ 0 < e ∧
        ∀ j ≤ H, ∀ b, Column N B b → let m := (a+j)*W+b
          2*p^e ≤ m^2 ∧ m^2 < 3*p^e := by
  obtain ⟨s,hs,hr,ht⟩ := PrimeBandAlignment.align (range (B+1))
    (fun i ↦ {p | Row (g i) N B p}) (fun i _ ↦ rows _ _ _) (fun _ _ _ h ↦ h.1)
  obtain ⟨W,hW,h2,hp,hb⟩ := period s hs B
  refine ⟨W,hW,fun H T ↦ ?_⟩
  obtain ⟨k,hk,h⟩ := ht (10000*(W+H*W+B)^2+T^2)
  obtain ⟨a,ha,hf⟩ := DyadicBandPlacement.fit (by omega : 0 < W) B H T hk
  refine ⟨a,k,ha,?_,?_⟩
  · intro j hj b hcol
    obtain ⟨l,u,ho,_⟩ := hcol
    obtain ⟨hl,hu⟩ := hf j hj b u
    have hadd : a*W ≤ (a+j)*W := Nat.mul_le_mul_right W (by omega)
    refine ⟨?_,?_,third (by omega : 6*2^k ≤ ((a+j)*W+b)^2) hu,by omega,hu⟩
    · have := dvd_mul_of_dvd_right h2 (a+j)
      rw [Nat.odd_iff] at ho ⊢
      omega
    intro hpr
    have hd := dvd_add (dvd_mul_of_dvd_right (hb b (by omega) u) (a+j)) (dvd_refl b)
    have := (Nat.prime_def_lt.mp hpr).2 b (by omega) hd
    omega
  intro i hi
  obtain ⟨p,hp',hrow⟩ := hr i (mem_range.mpr (by omega))
  obtain ⟨e,he,h₁,h₂⟩ := h p hp'
  refine ⟨p,e,hrow,hp p hp',he,fun j hj b hcol ↦ ?_⟩
  obtain ⟨hl,hu⟩ := hf j hj b hcol.2.1
  dsimp only
  omega


/-- Any nonempty subproduct, with at most one root selected at each
offset, is nonsquare even after multiplication by any divisor of N!.
The selection of the block may depend on the offset. -/
theorem independent (N B : ℕ) :
    ∃ W : ℕ, B < W ∧ ∀ H T : ℕ, ∃ a k : ℕ, T < a*W ∧
      (∀ j ≤ H, ∀ b, Column N B b → let m := (a+j)*W+b
        Odd m ∧ ¬ m.Prime ∧ ThirdQuarter m ∧ 6*2^k ≤ m^2 ∧ m^2 < 7*2^k ∧
        ∃ p > N, Detects m p ∧ ∀ v : ℕ, ¬ IsSquare (truncatedLog ((m*p^v)^2)).discr ∧
          Nonempty ((truncatedLog ((m*p^v)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^v)^2)))) ∧
      ∀ S : Finset ℕ, S.Nonempty → (∀ b ∈ S, Column N B b) →
        ∀ j : ℕ → ℕ, (∀ b ∈ S, j b ≤ H) →
          ∀ D : ℕ, D ∣ N.factorial →
            ¬ IsSquare ((D : ℚ) * ∏ b ∈ S, (truncatedLog (((a+j b)*W+b)^2)).discr) := by
  obtain ⟨W,hW,h⟩ := matrix N B (fun i b ↦ decide (b = i))
  refine ⟨W,hW,fun H T ↦ ?_⟩
  obtain ⟨a,k,ha,hc,hr⟩ := h H T
  refine ⟨a,k,ha,?_,?_⟩
  · intro j hj b hb
    obtain ⟨ho,hpr,hq,hl,hu⟩ := hc j hj b hb
    obtain ⟨p,e,⟨hp,h5,hN,_,hs⟩,hw,he,ht⟩ := hr b hb.2.1
    obtain ⟨hl',hu'⟩ := ht j hj b hb
    have hd : Detects ((a+j)*W+b) p := by
      refine ⟨hp,h5,⟨e,he,hl',hu'⟩,?_⟩
      obtain ⟨w,hw⟩ := hw
      have hn : jacobiSym (seed (((a+j)*W+b)^2)) p = -1 := by
        rw [hw,mul_comm (p-1),← mul_assoc,shift hp h5,hs b hb]
        simp
      have hn' := ZMod.nonsquare_of_jacobiSym_eq_neg_one hn
      rw [Int.cast_natCast] at hn'
      simp only [seed,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hn'
      exact hn'
    exact ⟨ho,hpr,hq,hl,hu,p,hN,hd,hd.tower (Nat.odd_iff.mp ho)⟩
  intro S hS hcol j hj D hD
  obtain ⟨i,hi⟩ := hS
  obtain ⟨p,e,⟨hp,h5,_,hd,hs⟩,⟨w,hw⟩,he,ht⟩ := hr i (hcol i hi).2.1
  have heq (b : ℕ) : (a+j b)*w*(p-1)+b = (a+j b)*W+b := by rw [hw]; ring
  have htest := translated_product hp h5 he S (fun b ↦ (a+j b)*w) D
    (fun b hb ↦ by
      rw [heq]
      exact ⟨(hc _ (hj b hb) b (hcol b hb)).1,ht _ (hj b hb) b (hcol b hb)⟩)
    (by
      rw [hd D hD,one_mul,prod_eq_single_of_mem i hi,hs i (hcol i hi)]
      · simp
      intro b hb hne
      rw [hs b (hcol b hb)]
      simp [hne])
  simpa only [heq,Int.cast_natCast] using htest

end Yamamura.Research.IndependentSquareBlocks
