module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distinguishing the labels 2^(a+1) 3^b

The prime supplied by a primitive divisor statement alone might have
even valuation. Here an elementary gap between squares gives both the
required parity and the order. We allow smaller labels of any shape.
-/

@[expose] public section
namespace Yamamura.Research.IntegerShiftSigns

def Label (t : ℕ) : Prop := ∃ a b : ℕ, t = 2^(a+1) * 3^b

private theorem gap {k z : ℕ} (hl : k*k < z) (hu : z < (k+1)*(k+1)) :
    ∃ r : ℕ, r.Prime ∧ Odd (z.factorization r) := by
  have hn : ¬ IsSquare z := by
    rintro ⟨n, rfl⟩
    rcases le_or_gt n k with h|h
    · exact hl.not_ge (Nat.mul_le_mul h h)
    · exact hu.not_ge (Nat.mul_le_mul h h)
  rw [Nat.isSquare_iff_even_factorization] at hn
  push Not at hn
  exact hn

private theorem divides {r z : ℕ} (ho : Odd (z.factorization r)) : r ∣ z := by
  by_contra h
  rw [Nat.factorization_eq_zero_of_not_dvd h, Nat.odd_iff] at ho
  contradiction

private theorem neg {r t : ℕ} (hd : r ∣ 2^t+1) : (2 : ZMod r)^t = -1 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem large {r t : ℕ} (hr : r.Prime) (ht : 0 < t) (he : Even t)
    (hd : r ∣ 2^t+1) : 5 ≤ r := by
  have h2 : r ≠ 2 := by
    rintro rfl
    have h := neg hd
    rw [show (2 : ZMod 2) = 0 by decide, zero_pow ht.ne'] at h
    exact (by decide : (0 : ZMod 2) ≠ -1) h
  have h3 : r ≠ 3 := by
    rintro rfl
    obtain ⟨k,rfl⟩ := he
    have h := neg hd
    rw [← two_mul, pow_mul, show (2 : ZMod 3)^2 = 1 by decide, one_pow] at h
    exact (by decide : (1 : ZMod 3) ≠ -1) h
  have h4 : r ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hr)
  have := hr.two_le
  omega

private theorem doubled {r t : ℕ} (hd : r ∣ 2^t+1) : (2 : ZMod r)^(2*t) = 1 := by
  rw [mul_comm, pow_mul, neg hd]
  ring

private theorem exact_order {r a b : ℕ} (h5 : 5 ≤ r)
    (hd : r ∣ 2^(2^(a+1)*3^b)+1)
    (h3 : 3 ∣ 2*(2^(a+1)*3^b) → (2 : ZMod r)^(2*(2^(a+1)*3^b)/3) ≠ 1) :
    orderOf (2 : ZMod r) = 2*(2^(a+1)*3^b) := by
  refine orderOf_eq_of_pow_and_pow_div_prime (doubled hd) ?_
  intro q hq hq'
  have h : q = 2 ∨ q = 3 := by
    rcases hq.dvd_mul.mp hq' with h|h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    rcases hq.dvd_mul.mp h with h|h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
    · exact .inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h))
  rcases h with rfl|rfl
  · rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), neg hd]
    intro he
    have hz : ((2 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]
      exact (congrArg (fun z : ZMod r => z + 1) he.symm).trans (neg_add_cancel _)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < r by omega))
      ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  · exact h3 hq'

private theorem no_smaller {r t u : ℕ} (ho : orderOf (2 : ZMod r) = 2*t)
    (hu : 0 < u) (hlt : u < t) : ¬ r ∣ 2^u+1 := by
  intro h
  have hdiv := orderOf_dvd_of_pow_eq_one (doubled h)
  rw [ho] at hdiv
  have := Nat.le_of_dvd (by omega) hdiv
  omega

/-- Every even 3-smooth label has a primitive prime of odd valuation. -/
theorem primitive {t : ℕ} (ht : Label t) :
    ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ Odd ((2^t+1 : ℕ).factorization r) ∧
      orderOf (2 : ZMod r) = 2*t := by
  obtain ⟨a,b,rfl⟩ := ht
  have he : Even (2^(a+1)*3^b) := by
    refine ⟨2^a*3^b, ?_⟩
    rw [pow_succ]
    ring
  have hp : 0 < 2^(a+1)*3^b := by positivity
  cases b with
  | zero =>
    obtain ⟨k,hk⟩ := he
    have hx : 2^(2^(a+1)*3^0) = (2:ℕ)^k * 2^k := by rw [hk, pow_add]
    have h₁ : 2^k*2^k < (2:ℕ)^(2^(a+1)*3^0)+1 := by omega
    have h₂ : (2:ℕ)^(2^(a+1)*3^0)+1 < (2^k+1)*(2^k+1) := by
      have hpos : 0 < (2:ℕ)^k := by positivity
      nlinarith
    obtain ⟨r,hr,hr'⟩ := gap h₁ h₂
    have hd := divides hr'
    have h5 := large hr hp ⟨k,hk⟩ hd
    refine ⟨r,hr,h5,hr',exact_order h5 hd ?_⟩
    intro h
    rw [pow_zero, mul_one, ← pow_succ'] at h
    exact False.elim ((by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  | succ b =>
    let u : ℕ := 2^(a+1)*3^b
    let y : ℕ := 2^u
    let c := y*y + 1 - y
    have hu : 0 < u := by unfold u; positivity
    have hy : 2 ≤ y := by
      calc
        2 = (2 : ℕ)^1 := by simp
        _ ≤ y := Nat.pow_le_pow_right (by decide) hu
    have hc : c+y = y*y+1 := Nat.sub_add_cancel (by nlinarith)
    have hl : (y-1)*(y-1) < c := by
      have : y-1+1 = y := by omega
      nlinarith
    have hu' : c < (y-1+1)*(y-1+1) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ y)]
      omega
    obtain ⟨r,hr,hr'⟩ := gap hl hu'
    have hrc := divides hr'
    have ht : 2^(a+1)*3^(b+1) = u*3 := by unfold u; rw [pow_succ 3, mul_assoc]
    have hid : (2:ℕ)^(2^(a+1)*3^(b+1))+1 = c*(y+1) := by
      rw [ht,pow_mul]
      change y^3 + 1 = _
      nlinarith [congrArg (fun x : ℕ => x*(y+1)) hc]
    have hd : r ∣ 2^(2^(a+1)*3^(b+1))+1 := hid.symm ▸ dvd_mul_of_dvd_left hrc (y+1)
    have h5 := large hr hp he hd
    have horder := exact_order h5 hd (by
      intro _ h
      rw [ht, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 3), mul_comm, pow_mul] at h
      have heq : (y : ZMod r)*(y : ZMod r) + 1 = (y : ZMod r) := by
        have heq' := congrArg (Nat.cast : ℕ → ZMod r) hc.symm
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one,
          (ZMod.natCast_eq_zero_iff _ _).mpr hrc, zero_add] using heq'
      have hsq : (y : ZMod r)^2 = 1 := by
        unfold y
        rw [Nat.cast_pow, Nat.cast_ofNat, h]
      rw [← pow_two, hsq, one_add_one_eq_two] at heq
      rw [← heq] at hsq
      have hz : ((3 : ℕ) : ZMod r) = 0 := by
        calc
          _ = (2:ZMod r)^2 - 1 := by norm_num
          _ = 0 := by rw [hsq, sub_self]
      exact (Nat.not_dvd_of_pos_of_lt (by decide) (show 3 < r by omega))
        ((ZMod.natCast_eq_zero_iff _ _).mp hz))
    refine ⟨r,hr,h5,?_,horder⟩
    have ho : ¬ r ∣ y+1 := no_smaller horder hu (by rw [ht]; omega)
    rw [hid, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd ho, add_zero]
    exact hr'

/-- A label at the top suffices. No restriction on the smaller positive
exponents is needed for this product. -/
theorem product {S : Finset ℕ} (hne : S.Nonempty) (hp : ∀ t ∈ S, 0 < t)
    (ht : Label (S.max' hne)) :
    ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ Odd ((∏ t ∈ S, (2^t+1 : ℕ)).factorization r) := by
  let t := S.max' hne
  have hmem : t ∈ S := S.max'_mem hne
  obtain ⟨r,hr,h5,ho,hord⟩ := primitive ht
  refine ⟨r,hr,h5,?_⟩
  have hn : ¬ r ∣ ∏ u ∈ S.erase t, (2^u+1 : ℕ) := by
    intro hd
    obtain ⟨u,hu,hd'⟩ := (hr.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hne',hu'⟩ := Finset.mem_erase.mp hu
    exact no_smaller hord (hp u hu') (lt_of_le_of_ne (S.le_max' _ hu') hne') hd'
  have hz : (∏ u ∈ S.erase t, (2^u+1 : ℕ)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (by intro u _; exact Nat.succ_ne_zero _)
  rw [← Finset.mul_prod_erase _ (fun u => (2^u+1 : ℕ)) hmem,
    Nat.factorization_mul (Nat.succ_ne_zero _) hz, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
  exact ho

end Yamamura.Research.IntegerShiftSigns
