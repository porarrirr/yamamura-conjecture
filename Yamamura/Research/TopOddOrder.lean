module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Prod
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic

/-! # Counting small orders without enumerating their tame factors

For an odd modulus n factor n = W * R, with each prime divisor of n dividing R.
Two units with the same residue modulo R and the same h = gcd(order,W)
are equal modulo n/h.  This also works for exponents larger than the
orders.  The application to odd valuation support is in the research note.
-/

public section

namespace Yamamura.Research.TopOddOrder

variable {x y n f g R W : ℕ}

private theorem raise_multiple (hx : x^f ≡ 1 [MOD n]) (h : f ∣ g) :
    x^g ≡ 1 [MOD n] := by
  obtain ⟨k,rfl⟩ := h
  rw [pow_mul]
  simpa only [one_pow] using hx.pow k

private theorem ordered (hn : Odd n) (hs : n = W * R)
    (hR : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ R)
    (hxy : y < x) (hc : x.Coprime n) (hf : 0 < f) (hg : 0 < g)
    (hx : x^f ≡ 1 [MOD n]) (hy : y^g ≡ 1 [MOD n])
    (hr : y ≡ x [MOD R]) (he : f.gcd W = g.gcd W) :
    y * f.gcd W ≡ x * f.gcd W [MOD n] := by
  have hw : W ≠ 0 := left_ne_zero_of_mul (hs ▸ hn.pos.ne' : W * R ≠ 0)
  have hR0 : R ≠ 0 := right_ne_zero_of_mul (hs ▸ hn.pos.ne' : W * R ≠ 0)
  let k := f.lcm g
  have hk : k ≠ 0 := Nat.lcm_ne_zero hf.ne' hg.ne'
  have hm : y^k ≡ x^k [MOD n] :=
    (raise_multiple hy (Nat.dvd_lcm_right _ _)).trans
      (raise_multiple hx (Nat.dvd_lcm_left _ _)).symm
  have hpw := Nat.pow_lt_pow_left hxy hk
  have hdiv := (Nat.modEq_iff_dvd' hpw.le).mp hm
  have hh := Nat.gcd_pos_of_pos_left W hf
  rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ hxy.le), ← Nat.sub_mul]
  apply (Nat.factorization_prime_le_iff_dvd hn.pos.ne'
    (mul_ne_zero (Nat.sub_ne_zero_of_lt hxy) hh.ne')).mp
  intro p hp
  by_cases hpn : p ∣ n
  · have : Fact p.Prime := ⟨hp⟩
    have hpxy := (Nat.modEq_iff_dvd' hxy.le).mp (hr.of_dvd (hR p hp hpn))
    have hpx : ¬p ∣ x := hp.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left hpn)
    have ht := Nat.multiplicity_pow_sub_pow (hn.of_dvd_nat hpn) hxy hpxy hpx hk
    simp only [Nat.multiplicity_eq_factorization hp] at ht
    have hv := (Nat.factorization_prime_le_iff_dvd hn.pos.ne'
      (Nat.sub_ne_zero_of_lt hpw)).mpr hdiv p hp
    have hb := (Nat.factorization_prime_le_iff_dvd hR0
      (Nat.sub_ne_zero_of_lt hxy)).mpr ((Nat.modEq_iff_dvd' hxy.le).mp hr) p hp
    have hsum : n.factorization p = W.factorization p + R.factorization p := by
      rw [hs, Nat.factorization_mul hw hR0, Finsupp.add_apply]
    have he' := congrArg (fun a : ℕ => a.factorization p) he
    rw [Nat.factorization_gcd hf.ne' hw, Nat.factorization_gcd hg.ne' hw,
      Finsupp.inf_apply, Finsupp.inf_apply] at he'
    rw [ht, show k = f.lcm g from rfl, Nat.factorization_lcm hf.ne' hg.ne',
      Finsupp.sup_apply] at hv
    rw [Nat.factorization_mul (Nat.sub_ne_zero_of_lt hxy) hh.ne', Finsupp.add_apply,
      Nat.factorization_gcd hf.ne' hw, Finsupp.inf_apply]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
    exact Nat.zero_le _

/-- Keep just the residue and the divisor shared by the exponent and W.
The exponents at x and y may differ. -/
theorem compress (hn : Odd n) (hs : n = W * R)
    (hR : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ R)
    (hcx : x.Coprime n) (hcy : y.Coprime n) (hf : 0 < f) (hg : 0 < g)
    (hx : x^f ≡ 1 [MOD n]) (hy : y^g ≡ 1 [MOD n])
    (hr : x ≡ y [MOD R]) (he : f.gcd W = g.gcd W) :
    x * f.gcd W ≡ y * g.gcd W [MOD n] := by
  rcases lt_trichotomy x y with h|h|h
  · rw [he]
    exact ordered hn hs hR h hcy hg hf hy hx hr he.symm
  · rw [he,h]
  · rw [← he]
    exact (ordered hn hs hR h hcx hf hg hx hy hr.symm he).symm

/-- A finite inequality for any allowed residues and small divisors.
The constant is one when the products are strictly below n. -/
theorem count {S A H : Finset ℕ} {F : ℕ → ℕ} {C : ℕ}
    (hn : Odd n) (hs : n = W * R)
    (hR : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ R)
    (hc : ∀ x ∈ S, x.Coprime n)
    (hf : ∀ x ∈ S, 0 < F x)
    (hp : ∀ x ∈ S, x^(F x) ≡ 1 [MOD n])
    (ha : ∀ x ∈ S, x % R ∈ A)
    (hh : ∀ x ∈ S, (F x).gcd W ∈ H)
    (hb : ∀ x ∈ S, x * F x < C * n) :
    S.card ≤ A.card * (H.card * C) := by
  let tag (x : ℕ) := (x % R, (F x).gcd W, x * (F x).gcd W / n)
  have hb' (x : ℕ) (hx : x ∈ S) : x * (F x).gcd W / n < C := by
    apply (Nat.div_lt_iff_lt_mul hn.pos).mpr
    exact lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.gcd_le_left _ (hf x hx))) (hb x hx)
  rw [← Finset.card_range C, ← Finset.card_product, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn tag
  · intro x hx
    exact Finset.mem_product.mpr ⟨ha x hx, Finset.mem_product.mpr
      ⟨hh x hx, Finset.mem_range.mpr (hb' x hx)⟩⟩
  · intro x hx y hy heq
    obtain ⟨hr,he,hq⟩ : x % R = y % R ∧ (F x).gcd W = (F y).gcd W ∧
        x * (F x).gcd W / n = y * (F y).gcd W / n := by
      simpa only [tag, Prod.mk.injEq] using heq
    have h := Nat.ext_div_modEq hq (compress hn hs hR (hc x hx) (hc y hy)
      (hf x hx) (hf y hy) (hp x hx) (hp y hy) hr he)
    rw [← he] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left W (hf x hx)) h

end Yamamura.Research.TopOddOrder
