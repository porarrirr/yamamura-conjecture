import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith

namespace Yamamura.Research.RoughResidueGap

/-- No small odd prime divides this number. -/
def RoughAwayFromTwo (K M : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ M → r ≠ 2 → K < r

theorem rough_mul {K M N : ℕ} (hm : RoughAwayFromTwo K M)
    (hn : RoughAwayFromTwo K N) : RoughAwayFromTwo K (M*N) := by
  intro r hp hdiv hr
  rcases hp.dvd_mul.mp hdiv with h|h
  · exact hm r hp h hr
  · exact hn r hp h hr

theorem prime_rough {K q : ℕ} (hq : q.Prime) (hk : K < q) :
    RoughAwayFromTwo K q := by
  intro r hr hd _
  have e : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
  simpa [e] using hk

/-- An odd nontrivial divisor must exceed the roughness threshold. -/
theorem large_odd_order {K M f : ℕ} (h : RoughAwayFromTwo K M)
    (hf : Odd f) (h1 : 1 < f) (hd : f ∣ M) : K < f := by
  have hp : (Nat.minFac f).Prime := Nat.minFac_prime (by omega)
  have hpf : Nat.minFac f ∣ f := Nat.minFac_dvd f
  have hn2 : Nat.minFac f ≠ 2 := by
    intro e
    rw [e] at hpf
    obtain ⟨s,hs⟩ := hf
    obtain ⟨t,ht⟩ := hpf
    omega
  have hsmall := Nat.le_of_dvd (by omega : 0 < f) hpf
  exact lt_of_lt_of_le (h _ hp (dvd_trans hpf hd) hn2) hsmall

/-- Arithmetic of an above-degree odd residue order: full splitting is
the only exception to the quantitative lower bound. -/
theorem top_order_large_or_one {K q f : ℕ} (hq : q.Prime) (hkq : K < q)
    (hrough : RoughAwayFromTwo K (q-1)) (hf : Odd f)
    (hd : f ∣ q*(q-1)) : f=1 ∨ K<f := by
  by_cases h : f=1
  · exact Or.inl h
  · have hpos : 0 < f := by obtain ⟨s,hs⟩ := hf; omega
    exact Or.inr (large_odd_order (rough_mul (prime_rough hq hkq) hrough)
      hf (by omega) hd)

/-- Once the harmonic degree bound is known, a short leading digit
rules out every nontrivial odd residue order. -/
theorem short_digit_excludes {K M f b : ℕ} (h : RoughAwayFromTwo K M)
    (hf : Odd f) (h1 : 1<f) (hd : f ∣ M) (hfit : f+1 ≤ b) : K+2 ≤ b := by
  have hgt := large_odd_order h hf h1 hd
  omega

theorem two_orbit_digit {K M f b : ℕ} (h : RoughAwayFromTwo K M)
    (hf : Odd f) (h1 : 1<f) (hd : f ∣ M) (hfit : 2*f+2≤b) :
    2*K+4 ≤ b := by
  have hgt := large_odd_order h hf h1 hd
  omega

/-- Every leading digit of a prime-square degree is strictly less than
the prime root, from b<P and b*P≤q² alone. -/
theorem digit_lt_square_root {b P q : ℕ} (hb : b<P) (hn : b*P≤q*q)
    (hq : 0<q) : b<q := by
  by_contra! h
  have hb0 : 0<b := by omega
  have h1 := Nat.mul_lt_mul_of_pos_left hb hb0
  have h2 := Nat.mul_le_mul h h
  omega

/-- If the odd order is at least half the root, the two-orbit leading
digit inequality is impossible. This includes the safe-prime case. -/
theorem big_order_no_two_orbits {b P q f : ℕ} (hb : b<P) (hn : b*P≤q*q)
    (hq : 0<q) (hf : q≤2*f+2) : ¬2*f+2≤b := by
  have hlt := digit_lt_square_root hb hn hq
  omega

def Q : ℕ := 12203587837428419486603

theorem fixed_factorization : Q-1=2*1106629*5513856874087169 := by decide

private def anchorCover : Bool :=
  let n := Q*Q
  let k := 2^n.log2
  decide (3*k<2*n ∧ 4*n<7*k) &&
  Q%140==3 && Q%3==2 && Q%11==10 &&
  ([(2,193),(4,3),(6,313),(8,353),(10,3)] : List (ℕ×ℕ)).all
    (fun (j,p) => (j*n-1)%p==0) &&
  ([(2,3),(4,241),(6,337),(8,3),(10,11)] : List (ℕ×ℕ)).all
    (fun (j,p) => (j*n+1)%p==0)

theorem anchor_cover : anchorCover = true := by decide

end Yamamura.Research.RoughResidueGap
