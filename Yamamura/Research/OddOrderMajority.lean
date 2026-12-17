module

public import Yamamura.Research.TopOddOrder
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Ring

/-! # Counting residues with many odd local orders

The set of successful local tests can depend on the integer being counted.
All weights and bounds are integral.
-/

public section

namespace Yamamura.Research.OddOrderMajority

open Finset
open scoped Classical

/-- Having an odd annihilating exponent is equivalent to odd order on units. -/
def good {r : ℕ} (x : ZMod r) : Prop := ∃ e : ℕ, Odd e ∧ x ^ e = 1

noncomputable def weight (a b : ℕ) {r : ℕ} (x : ZMod r) : ℕ :=
  if good x then a else b

variable {a b r : ℕ}

theorem opposite (hr : r.Prime) (ho : Odd r) (x : ZMod r)
    (hx : good x) : ¬ good (-x) := by
  rintro ⟨j,hj,hy⟩
  obtain ⟨i,hi,hx⟩ := hx
  have hn : (-1 : ZMod r) = 1 := calc
    (-1 : ZMod r) = -(x ^ i) ^ j := by rw [hx, one_pow]
    _ = (-x) ^ (i*j) := by rw [(hi.mul hj).neg_pow, pow_mul]
    _ = 1 := by rw [mul_comm, pow_mul, hy, one_pow]
  have h2 : (2 : ZMod r) = 0 := by
    calc
      (2 : ZMod r) = 1 + 1 := by ring
      _ = -1 + 1 := congrArg (· + 1) hn.symm
      _ = 0 := neg_add_cancel _
  have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h2)
  have := hr.two_le
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  rw [show r = 2 by omega] at ho
  exact (by decide : ¬ Odd 2) ho

theorem local_sum (hr : r.Prime) (ho : Odd r) (hab : b ≤ a) [NeZero r] :
    2 * (∑ x : ZMod r, weight a b x) ≤ (a+b)*r := by
  have hs : (∑ x : ZMod r, weight a b (-x)) = ∑ x : ZMod r, weight a b x :=
    Equiv.sum_comp (Equiv.neg (ZMod r)) (weight a b)
  rw [two_mul]
  calc
    _ = ∑ x : ZMod r, (weight a b x + weight a b (-x)) := by rw [sum_add_distrib, hs]
    _ ≤ ∑ _x : ZMod r, (a+b) := by
      refine sum_le_sum fun x _ => ?_
      unfold weight
      by_cases hx : good x
      · rw [ite_eq_left hx, ite_eq_right (opposite hr ho x hx)]
      · rw [ite_eq_right hx]
        split <;> omega
    _ = _ := by simp [ZMod.card, mul_comm]

private theorem combine {x y : ℕ} {P : Finset ℕ}
    (hp : ∀ r ∈ P, Nat.Prime r) (h : ∀ r ∈ P, x ≡ y [MOD r]) :
    x ≡ y [MOD ∏ r ∈ P, r] := by
  induction P using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert r P hr ih =>
    simp only [forall_mem_insert] at hp h
    have hc : r.Coprime (∏ i ∈ P, i) := by
      refine Nat.coprime_prod_right_iff.mpr fun i hi =>
        (Nat.coprime_primes hp.1 (hp.2 i hi)).mpr ?_
      exact fun he => hr (he.symm ▸ hi)
    rw [prod_insert hr, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨h.1, ih hp.2 h.2⟩

/-- A weighted upper tail bound for the number of successful tests. -/
theorem tail {P A : Finset ℕ} {s : ℕ}
    (hp : ∀ r ∈ P, Nat.Prime r) (ho : ∀ r ∈ P, Odd r)
    (hab : b ≤ a) (hlt : ∀ x ∈ A, x < ∏ r ∈ P, r)
    (hm : ∀ x ∈ A, ∃ D ⊆ P, D.card = s ∧ ∀ r ∈ D, good (x : ZMod r)) :
    2 ^ P.card * (A.card * (a^s * b^(P.card-s))) ≤
      (a+b)^P.card * ∏ r ∈ P, r := by
  classical
  let : ∀ i : P, NeZero i.val := fun i => ⟨(hp _ i.property).ne_zero⟩
  let code (x : ℕ) : ∀ i : P, ZMod i.val := fun i => x
  let wt (y : ∀ i : P, ZMod i.val) := ∏ i : P, weight a b (y i)
  have hinj : Set.InjOn code A := by
    intro x hx y hy he
    have h := combine hp (x := x) (y := y) fun r hr =>
      (ZMod.natCast_eq_natCast_iff x y r).mp (congrFun he ⟨r,hr⟩)
    exact (Nat.mod_eq_of_lt (hlt x hx)).symm.trans
      (Eq.trans h (Nat.mod_eq_of_lt (hlt y hy)))
  have low (x : ℕ) (hx : x ∈ A) : a^s * b^(P.card-s) ≤ wt (code x) := by
    obtain ⟨D,hD,hs,hd⟩ := hm x hx
    have hw : wt (code x) = ∏ r ∈ P, weight a b (x : ZMod r) :=
      prod_attach P (fun r => weight a b (x : ZMod r))
    rw [hw, ← prod_sdiff hD, mul_comm (∏ i ∈ P \ D, weight a b (x : ZMod i)), ← hs, ← card_sdiff_of_subset hD,
        ← prod_const, ← prod_const]
    apply Nat.mul_le_mul
    · exact prod_le_prod fun i hi => le_of_eq (by simp [weight, hd i hi])
    · apply prod_le_prod
      intro i _
      unfold weight
      split <;> omega
  have hsum : A.card * (a^s * b^(P.card-s)) ≤ ∑ y, wt y := calc
    _ = ∑ _x ∈ A, a^s * b^(P.card-s) := by simp
    _ ≤ ∑ x ∈ A, wt (code x) := sum_le_sum low
    _ = ∑ y ∈ A.image code, wt y := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  refine (Nat.mul_le_mul_left _ hsum).trans ?_
  unfold wt
  rw [← Fintype.prod_sum (fun (i : P) (x : ZMod i.val) => weight a b x)]
  calc
    _ = ∏ i : P, 2 * ∑ x : ZMod i.val, weight a b x := by
      rw [prod_mul_distrib]; simp
    _ ≤ ∏ i : P, (a+b)*i.val :=
      prod_le_prod fun i _ => local_sum (hp i i.property) (ho i i.property) hab
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe]
      exact congrArg ((a+b)^P.card * ·) (prod_attach P id)

/-- The odd exponent at each prime may vary with x. In the application
one can take the valuation at a different conductor for each prime. -/
theorem count {P S H : Finset ℕ} {n W C s : ℕ} {F : ℕ → ℕ}
    (hn : Odd n) (hs : n = W * ∏ r ∈ P, r)
    (hp : ∀ r ∈ P, Nat.Prime r) (hR : ∀ r : ℕ, r.Prime → r ∣ n → r ∈ P)
    (hab : b ≤ a)
    (hc : ∀ x ∈ S, x.Coprime n) (hf : ∀ x ∈ S, 0 < F x)
    (he : ∀ x ∈ S, x^(F x) ≡ 1 [MOD n])
    (hh : ∀ x ∈ S, (F x).gcd W ∈ H)
    (hb : ∀ x ∈ S, x * F x < C * n)
    (hm : ∀ x ∈ S, ∃ D ⊆ P, D.card = s ∧
      ∀ r ∈ D, ∃ j : ℕ, Odd j ∧ x^j ≡ 1 [MOD r]) :
    2^P.card * (S.card * (a^s * b^(P.card-s))) ≤
      ((a+b)^P.card * ∏ r ∈ P, r) * (H.card * C) := by
  let R := ∏ r ∈ P, r
  let A := S.image (· % R)
  have hRp (r : ℕ) (hr : r ∈ P) : r ∣ R := dvd_prod_of_mem (fun i => i) hr
  have hR0 : 0 < R := Nat.pos_of_ne_zero (right_ne_zero_of_mul
    (hs ▸ hn.pos.ne' : W * R ≠ 0))
  have hRn : R ∣ n := hs.symm ▸ dvd_mul_left R W
  have hlt (y : ℕ) (hy : y ∈ A) : y < R := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact Nat.mod_lt _ hR0
  have hgood (y : ℕ) (hy : y ∈ A) :
      ∃ D ⊆ P, D.card = s ∧ ∀ r ∈ D, good (y : ZMod r) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨D,hd,hds,hj⟩ := hm x hx
    refine ⟨D,hd,hds,fun r hr => ?_⟩
    obtain ⟨j,hjo,hjx⟩ := hj r hr
    refine ⟨j,hjo,?_⟩
    have hz : x % R ≡ x [MOD r] := (Nat.mod_modEq x R).of_dvd (hRp _ (hd hr))
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod r), ZMod.natCast_eq_natCast_iff]
    exact (hz.pow j).trans hjx
  have hA := tail hp (fun r hr => hn.of_dvd_nat ((hRp _ hr).trans hRn)) hab hlt hgood
  have hS : S.card ≤ A.card * (H.card * C) :=
    TopOddOrder.count hn hs (fun r hr hd => hRp _ (hR r hr hd)) hc hf he
      (fun x hx => mem_image_of_mem _ hx) hh hb
  calc
    _ ≤ 2^P.card * ((A.card * (H.card * C)) * (a^s * b^(P.card-s))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hS)
    _ = 2^P.card * (A.card * (a^s * b^(P.card-s))) * (H.card*C) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hA

end Yamamura.Research.OddOrderMajority
