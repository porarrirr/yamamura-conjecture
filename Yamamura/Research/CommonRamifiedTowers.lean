module

public import Yamamura.Research.RamifiedSign
public import Yamamura.Research.DyadicReturn
public import Yamamura.Research.IndependentSquareBlocks
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! # One ramified prime for a progression of odd cores -/

@[expose] public section
namespace Yamamura.Research.CommonRamifiedTowers

open RamifiedSign TranslatedSquareBlocks OddSquare IndependentSquareBlocks Finset
open TruncatedLogConductorProduct

/-- Copy one simultaneously nonzero row to unboundedly large primes.
In particular, the new prime can be taken above every degree in the row. -/
theorem transfer {p : ℕ} (hp : p.Prime) (ho : Odd p) (s : Finset ℕ)
    (hs : ∀ d ∈ s, Odd d ∧ jacobiSym (RamifiedSign.norm d) p ≠ 0) (T : ℕ) :
    ∃ q : ℕ, T < q ∧ q.Prime ∧ Odd q ∧ ∀ d ∈ s, d < q ∧
      (((H d).eval 1 : ℤ) : ZMod q) ≠ 0 ∧
      ∀ e : ℕ, 0 < e → jacobiSym (conductorProduct (d*q^e)) q =
        jacobiSym (RamifiedSign.norm d) p := by
  let D (d : ℕ) := (RamifiedSign.norm d).natAbs
  have hd (d : ℕ) (h : d ∈ s) : p.Coprime (D d) := by
    have hh := (hs d h).2
    rw [Ne,jacobiSym.eq_zero_iff,Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast] at hh
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one]
    exact of_not_not fun h' ↦ hh ⟨hp.ne_zero,h'⟩
  let M := 4 * ∏ d ∈ s, D d
  have hc : p.Coprime M := (show p.Coprime 4 from
    (Nat.coprime_two_left.mpr ho).symm.pow_right 2).mul_right (Nat.Coprime.prod_right hd)
  have hm : M ≠ 0 := by
    rintro h
    exact hp.not_dvd_one (by
      rw [h,Nat.coprime_zero_right] at hc
      rw [hc])
  let V (d : ℕ) := ((H d).eval 1).natAbs
  obtain ⟨q,ht,hq,heq⟩ := Nat.forall_exists_prime_gt_and_modEq
    (T + s.sup (fun d ↦ d) + s.sup V + 2) hm hc
  have hqo := hq.odd_of_ne_two (by omega)
  refine ⟨q,by omega,hq,hqo,fun d h ↦ ?_⟩
  have hl : d < q := by
    have h' := le_sup (f := fun d : ℕ ↦ d) h
    omega
  have h1 : (((H d).eval 1 : ℤ) : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hdiv
    have hv := value_pos (show 0 < d by have := Nat.odd_iff.mp (hs d h).1; omega)
    have hv' : (q:ℤ) ≤ (H d).eval 1 := Int.le_of_dvd hv hdiv
    have hb : q ≤ V d := by unfold V; omega
    have := le_sup (f := V) h
    omega
  refine ⟨hl,h1,fun e he ↦ ?_⟩
  rw [ramified_sign hq hqo (hs d h).1 hl he h1,jacobiSym.mod_right _ hqo,
    jacobiSym.mod_right (RamifiedSign.norm d) ho]
  exact congrArg (jacobiSym (RamifiedSign.norm d))
    (show q % (4*D d) = p % (4*D d) from
      heq.of_dvd (Nat.mul_dvd_mul_left 4 (dvd_prod_of_mem D h)))

private lemma no_small {Y u : ℕ} (h : u ≡ 1 [MOD Y.factorial]) :
    ∀ p ≤ Y, ¬ Detects u p := by
  rintro p hp ⟨hpr,h5,_,hns⟩
  let : Fact p.Prime := ⟨hpr⟩
  have hm := (h.of_dvd (Nat.dvd_factorial (show 0 < p-1 by omega) (by omega))).pow 2
  rw [one_pow] at hm
  have h2 : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have he : (2:ZMod p)^(u^2) = 2^1 := by
    have hn := ZMod.pow_card_sub_one_eq_one h2
    rw [pow_eq_pow_mod (u^2) hn,pow_eq_pow_mod 1 hn]
    exact congrArg ((2:ZMod p)^·) hm
  apply hns
  exact ⟨3,by rw [he]; ring⟩


private lemma cores (Y L T : ℕ) :
    ∃ U k p : ℕ, T < U ∧ p.Prime ∧ Odd p ∧ ∀ i < L,
      let u := U + 2*Y.factorial*i
      3 ≤ u ∧ Odd u ∧ ¬u.Prime ∧ u ≡ 1 [MOD Y.factorial] ∧
        6*2^k < u^2 ∧ u^2 < 7*2^k ∧ jacobiSym (RamifiedSign.norm (u^2)) p = -1 := by
  let F := Y.factorial
  have hF : 0 < F := Nat.factorial_pos _
  let B := 2*F*L+1
  obtain ⟨W,_,h⟩ := matrix 0 B (fun _ _ ↦ true)
  obtain ⟨a,k,ha,hc,hr⟩ := h F T
  obtain ⟨p,e,⟨hp,h5,_,_,hs⟩,⟨w,hw⟩,he,ht⟩ := hr 0 (Nat.zero_le _)
  let j := F-a%F
  have hj : j ≤ F := Nat.sub_le _ _
  have hd : F ∣ a+j := by
    have := Nat.mod_le a F
    have := Nat.mod_lt a hF
    rw [show a+j = (a-a%F)+F by unfold j; omega]
    exact dvd_add (Nat.dvd_sub_mod _) (dvd_refl _)
  refine ⟨(a+j)*W+2*F+1,k,p,?_,hp,hp.odd_of_ne_two (by omega),fun i hi ↦ ?_⟩
  · have := Nat.mul_le_mul_right W (Nat.le_add_right a j)
    omega
  let b := 2*F*(i+1)+1
  have hb : Column 0 B b := by
    have h₁ := Nat.mul_le_mul_left (2*F) (show i+1 ≤ L from hi)
    have h₂ := Nat.le_mul_of_pos_right (2*F) (show 0 < i+1 by omega)
    refine ⟨by unfold b; omega,by unfold b B; omega,⟨F*(i+1),by unfold b; ring⟩,
      by unfold b; positivity⟩
  have hmin := hb.1
  obtain ⟨ho,hpr,_,hl,hu⟩ := hc j hj b hb
  obtain ⟨hl',hu'⟩ := ht j hj b hb
  dsimp only
  rw [show (a+j)*W+2*F+1+2*Y.factorial*i = (a+j)*W+b by unfold b F; ring]
  refine ⟨by omega,ho,hpr,?_,?_,hu,?_⟩
  · have hz : F ∣ (a+j)*W+2*F*(i+1) :=
      dvd_add (dvd_mul_of_dvd_left hd W) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    unfold b
    rw [←add_assoc]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hz).add_right 1
  · have hodd := Nat.odd_iff.mp (show Odd (((a+j)*W+b)^2) from ho.pow)
    have heven : 2 ∣ 6*2^k := dvd_mul_of_dvd_left (by decide) _
    omega
  rw [norm_sign hp h5 he ho.pow hl' hu']
  rw [hw,mul_comm (p-1),←mul_assoc,shift hp h5,hs b hb]
  rfl

private lemma again {Y q k : ℕ} (hq : q.Prime) (hy : Y < q) (T : ℕ) :
    ∃ v r : ℕ, T < v ∧ ∀ u : ℕ, u ≡ 1 [MOD Y.factorial] → 6*2^k < u^2 → u^2 < 7*2^k →
      (6*2^r < (u*q^v)^2 ∧ (u*q^v)^2 < 7*2^r) ∧
        ThirdQuarter (u*q^v) ∧ ∀ p ≤ Y, ¬ Detects (u*q^v) p := by
  let E := Y.factorial.totient
  have hE : 0 < E := Nat.totient_pos.mpr (Nat.factorial_pos _)
  have hco : q.Coprime Y.factorial := by
    rw [hq.coprime_iff_not_dvd,hq.dvd_factorial]; omega
  obtain ⟨v,r,hv,h⟩ := DyadicReturn.common (a := 6*2^k)
    (show 0 < (q^E)^2 from pow_pos (pow_pos hq.pos _) _) (show 0 < 7*2^k by positivity) T
  refine ⟨E*v,k+r,hv.trans_le (Nat.le_mul_of_pos_left _ hE),fun u hu hl hh ↦ ?_⟩
  have hh' := h _ hl hh
  rw [mul_assoc 6,←pow_add,mul_assoc 7,←pow_add,
    show ((q^E)^2)^v = (q^(E*v))^2 by rw [pow_mul q, ←pow_mul, mul_comm 2, pow_mul],
    ←mul_pow] at hh'
  refine ⟨hh',third hh'.1.le hh'.2,no_small ?_⟩
  have hpow : q^E ≡ 1 [MOD Y.factorial] := Nat.ModEq.pow_totient hco
  simpa only [one_pow,mul_one,pow_mul] using hu.mul (hpow.pow v)


private lemma different {u q : ℕ} (hu : 3 ≤ u) (hq : u^2 < q) (v : ℕ) :
    ¬ Detects (u*q^v) q := by
  rintro ⟨hp,_,⟨e,_,hl,hh⟩,_⟩
  rw [mul_pow,←pow_mul] at hl hh
  rcases le_or_gt e (v*2) with h|h
  · have := Nat.mul_le_mul (by nlinarith : 3 ≤ u^2) (Nat.pow_le_pow_right hp.pos h)
    omega
  have := Nat.mul_lt_mul_of_pos_right hq (pow_pos hp.pos (v*2))
  rw [mul_comm q,←pow_succ] at this
  have := this.trans_le (Nat.pow_le_pow_right hp.pos h)
  omega

/-- An arbitrarily long progression with one unbounded ramified prime.
The Galois conclusion holds at every positive exponent. Unboundedly many
common exponents return all degrees to Q3 and avoid every detector ≤ Y. -/
theorem common (Y L T : ℕ) :
    ∃ U : ℕ, T < U ∧ ∀ M : ℕ, ∃ q : ℕ, M < q ∧ Y < q ∧ q.Prime ∧
      (∀ i < L, let u := U+2*Y.factorial*i
        3 ≤ u ∧ Odd u ∧ ¬u.Prime ∧ u^2 < q ∧
        ∀ v : ℕ, 0 < v → let m := u*q^v
          ¬ Detects m q ∧ jacobiSym (conductorProduct (m^2)) q = -1 ∧
          ¬ IsSquare (truncatedLog (m^2)).discr ∧
          Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2)))) ∧
      ∀ R : ℕ, ∃ v r : ℕ, R < v ∧ ∀ i < L, let m := (U+2*Y.factorial*i)*q^v
        (6*2^r < m^2 ∧ m^2 < 7*2^r) ∧ ThirdQuarter m ∧ ∀ p ≤ Y, ¬ Detects m p := by
  obtain ⟨U,k,p,hT,hp,ho,h⟩ := cores Y L T
  let u (i : ℕ) := U+2*Y.factorial*i
  let s := (range L).image fun i ↦ (u i)^2
  have hs : ∀ d ∈ s, Odd d ∧ jacobiSym (RamifiedSign.norm d) p ≠ 0 := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    obtain ⟨_,hu,_,_,_,_,hh⟩ := h i (mem_range.mp hi)
    exact ⟨hu.pow,hh.trans_ne (by decide)⟩
  refine ⟨U,hT,fun M ↦ ?_⟩
  obtain ⟨q,hM,hq,hqo,hq'⟩ := transfer hp ho s hs (M+Y)
  refine ⟨q,by omega,by omega,hq,?_,fun R ↦ ?_⟩
  · intro i hi
    obtain ⟨hl,hu,hc,_,_,_,hn⟩ := h i hi
    obtain ⟨hlt,h1,hsg⟩ := hq' _ (mem_image_of_mem _ (mem_range.mpr hi))
    refine ⟨hl,hu,hc,hlt,fun v hv ↦ ⟨different hl hlt v,?_,?_⟩⟩
    · rw [mul_pow,←pow_mul]
      exact (hsg (v*2) (by omega)).trans hn
    have ht := hsg 1 (by decide)
    have hnq := ramified_sign hq hqo hu.pow hlt (by decide : 0 < 1) h1
    exact RamifiedSign.symmetric hq hqo hu hl hlt h1 (hnq.symm.trans (ht.trans hn)) v hv
  obtain ⟨v,r,hv,hr⟩ := again (k := k) hq (by omega : Y < q) R
  refine ⟨v,r,hv,fun i hi ↦ ?_⟩
  obtain ⟨_,_,_,he,h₁,h₂,_⟩ := h i hi
  exact hr _ he h₁ h₂

end Yamamura.Research.CommonRamifiedTowers
