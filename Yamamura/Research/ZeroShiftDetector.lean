module

public import Yamamura.Research.OddSquareCriterion
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.Prime

/-! # Second-band test with the odd part of the period dividing the exponent -/

@[expose] public section
namespace Yamamura.Research.OddSquare.ZeroShiftDetector

/-- At p = 8v+1, if 2^(2v) = -1 then both primitive fourth roots z
give a square unit 1+z. No choice of a square root of -1 is required. -/
theorem fourth {p v : ℕ} [Fact p.Prime] (he : p = 8*v+1) (hv : Odd v)
    (ht : (2 : ZMod p)^(2*v) = -1) {z : ZMod p} (hz : z^2 = -1) :
    z+1 ≠ 0 ∧ IsSquare (z+1) := by
  have hp : (z+1)^(p/2) = 1 := by
    have hsq : (z+1)^2 = 2*z := by
      calc
        _ = z^2 + 2*z + 1 := by ring
        _ = _ := by rw [hz]; ring
    rw [show p/2 = 2*(2*v) by omega, pow_mul, hsq, mul_pow, ht, pow_mul, hz,
      hv.neg_one_pow, neg_one_mul, neg_neg]
  have hp' : 0 < p/2 := by
    have h := Nat.odd_iff.mp hv
    omega
  have hn : z+1 ≠ 0 := by
    intro h
    rw [h, zero_pow hp'.ne'] at hp
    exact zero_ne_one hp
  exact ⟨hn, (ZMod.euler_criterion p hn).mpr hp⟩

/-- For all odd multiples s of v, the second-band symbol of the
cumulative product of length s is negative under the quartic condition. -/
theorem negative {p v s : ℕ} (hp : p.Prime) (he : p = 8*v+1) (hv : Odd v)
    (h3 : p % 3 = 2) (ht : (2 : ZMod p)^(2*v) = -1)
    (ho : Odd s) (hd : v ∣ s) : ¬ IsSquare (3*(2^s+1) : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn : ¬ IsSquare (3 : ZMod p) := by
    have hr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3)
      (by omega) (by decide)
    rw [← ZMod.natCast_mod p 3, h3] at hr
    norm_num at hr
    intro h
    obtain ⟨x,hx⟩ := hr.mp h
    exact (by decide : ∀ y : ZMod 3, 2 ≠ y*y) x hx
  have hz : ((2 : ZMod p)^s)^2 = -1 := by
    obtain ⟨k,hk⟩ := hd
    have hk' : Odd k := (Nat.odd_mul.mp (hk ▸ ho)).2
    rw [← pow_mul, hk, show v*k*2 = 2*v*k by ring, pow_mul, ht, hk'.neg_one_pow]
  obtain ⟨hne,y,hy⟩ := fourth he hv ht hz
  rintro ⟨x,hx⟩
  apply hn
  refine ⟨x/y, ?_⟩
  rw [div_mul_div_comm, ← hy, eq_div_iff hne, hx]

/-- The degree and its prime-power inflations have a common detector. -/
theorem detects {p v m : ℕ} (hp : p.Prime) (he : p = 8*v+1) (hv : Odd v)
    (h3 : p % 3 = 2) (ht : (2 : ZMod p)^(2*v) = -1)
    (hm : Odd m) (hd : v ∣ m^2)
    (hb : ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e) :
    Detects m p := by
  have := Nat.odd_iff.mp hv
  exact ⟨hp, by omega, hb, negative hp he hv h3 ht (hm.pow : Odd (m^2)) hd⟩

/-- At the base root, the odd period 119 = 7 × 17 divides the root. -/
theorem tower (j : ℕ) :
    ¬ IsSquare (truncatedLog ((1284605*953^j)^2)).discr ∧
    Nonempty ((truncatedLog ((1284605*953^j)^2)).Gal ≃*
      Equiv.Perm (Fin ((1284605*953^j)^2))) := by
  have h : Detects 1284605 953 :=
    detects (v := 119) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨4, by decide⟩
  exact h.tower (by decide) j

end Yamamura.Research.OddSquare.ZeroShiftDetector
