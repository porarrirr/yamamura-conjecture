import Yamamura.Research.EvenMersenneAvailability
import Mathlib.Data.Nat.ChineseRemainder

set_option autoImplicit false

namespace Yamamura.Research.PrimitivePlacementCRT

open EvenMersenneAvailability

private theorem fresh_polynomial_divisor {t m B : ℕ} (ht : 0 < t) (hm : 0 < m) (hB : 0 < B) :
    ∃ q a : ℕ, q.Prime ∧ ¬q ∣ B*m ∧ q ∣ t*(a*a)+t+m := by
  let A := t+m
  let C := B*m
  let J := 1 + t*A*C^2
  have hJ : 1 < J := by
    have hh : 0 < t*A*C^2 := Nat.mul_pos (Nat.mul_pos ht (by dsimp [A]; omega))
      (pow_pos (Nat.mul_pos hB hm) 2)
    omega
  let q := J.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : J ≠ 1)
  have hD : q ∣ J := Nat.minFac_dvd J
  refine ⟨q,A*C,hq,?_,?_⟩
  · intro H
    have H' : q ∣ t*A*C^2 := dvd_mul_of_dvd_right (dvd_pow (show q ∣ C from H) (by decide)) _
    have h0 := Nat.mod_eq_zero_of_dvd hD
    change (1 + t*A*C^2) % q = 0 at h0
    rw [Nat.add_mod, Nat.mod_eq_of_lt hq.one_lt, Nat.mod_eq_zero_of_dvd H', add_zero,
      Nat.mod_eq_of_lt hq.one_lt] at h0
    omega
  · have hEq : t*(A*C*(A*C))+t+m = A*J := by dsimp [J,A]; ring
    rw [hEq]
    exact dvd_mul_of_dvd_right hD _

/-- Formal specialization of the Schur/CRT obstruction of #233/#245.
A fixed finite list of rational quadratic candidate formulas cannot stay
prime on every large odd input. -/
theorem finite_formula_obstruction (L : List (ℕ × ℕ))
    (hL : ∀ v ∈ L, 0 < v.1 ∧ 0 < v.2) :
    ∃ B r T : ℕ, 0 < B ∧ Even B ∧ Odd r ∧
      ∀ s, T ≤ s → s ≡ r [MOD B] →
        ∀ v ∈ L, ∀ p : ℕ, v.2*p = v.1*(s*s)+v.1+v.2 → ¬ p.Prime := by
  induction L with
  | nil => exact ⟨2,1,0,by decide,by decide,by decide,by simp⟩
  | cons v L ih =>
    obtain ⟨B,r,T,hB,hBE,hr,hOld⟩ :=
      ih (fun w hw ↦ hL w (List.mem_cons_of_mem _ hw))
    obtain ⟨ht,hm⟩ := hL v (by simp)
    obtain ⟨q,a,hq,hFresh,hDiv⟩ := fresh_polynomial_divisor ht hm hB
    have hqB : ¬q ∣ B := fun h ↦ hFresh (dvd_mul_of_dvd_left h _)
    have hqm : ¬q ∣ v.2 := fun h ↦ hFresh (dvd_mul_of_dvd_right h _)
    have hCo : B.Coprime q := (hq.coprime_iff_not_dvd.mpr hqB).symm
    let z := Nat.chineseRemainder hCo r a
    have hzB : (z : ℕ) ≡ r [MOD B] := z.property.1
    have hzq : (z : ℕ) ≡ a [MOD q] := z.property.2
    have hEven : Even (B*q) := hBE.mul_right _
    have hzOdd : Odd (z : ℕ) := by
      apply Nat.odd_iff.mpr
      have h₂ := hzB.of_dvd (even_iff_two_dvd.mp hBE)
      change (z : ℕ) % 2 = r % 2 at h₂
      exact h₂.trans (Nat.odd_iff.mp hr)
    refine ⟨B*q,z,max T (q*v.2+1),Nat.mul_pos hB hq.pos,hEven,hzOdd,?_⟩
    intro s hs hsMod w hw p hpEq hp
    have hsB := (hsMod.of_dvd (dvd_mul_right B q)).trans hzB
    have hsq := (hsMod.of_dvd (show q ∣ B*q from ⟨B,Nat.mul_comm B q⟩)).trans hzq
    rcases List.mem_cons.mp hw with hw | hw
    · subst w
      have heq : v.1*(s*s)+v.1+v.2 ≡ v.1*(a*a)+v.1+v.2 [MOD q] :=
        (((hsq.mul hsq).mul_left v.1).add_right v.1).add_right v.2
      have hqD := Nat.modEq_zero_iff_dvd.mp (heq.trans (Nat.modEq_zero_iff_dvd.mpr hDiv))
      rw [← hpEq] at hqD
      have hqp := (hq.dvd_mul.mp hqD).resolve_left hqm
      have heq' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      have hS : q*v.2 < s := by omega
      have hBig : s ≤ v.1*(s*s)+v.1+v.2 := by

        have hS2 : s ≤ s*s := by simpa only [pow_two] using Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) s
        have hM : s*s ≤ v.1*(s*s) := by
          simpa only [one_mul] using Nat.mul_le_mul_right (s*s) (show 1 ≤ v.1 by omega)
        omega
      rw [← hpEq, ←heq', Nat.mul_comm] at hBig
      omega
    · exact hOld s (by omega) hsB w hw p hpEq hp

/-- In an infinite arithmetic progression of odd roots, all probes from
the plus-one family with a fixed bound on the complementary quotient
are absent once the root is large enough. -/
theorem bounded_even_quotient_obstruction (K : ℕ) :
    ∃ B r T : ℕ, 0 < B ∧ Even B ∧ Odd r ∧
      ∀ s, T ≤ s → s ≡ r [MOD B] →
        ∀ d m p e, 5 ≤ d → d % 4 = 1 → 1 ≤ m → m ≤ K →
          s*s+1 = 2*d*m → p.Prime → p % 8 = 3 →
          orderOf (2 : ZMod p) = 2*d → 1 ≤ e →
          2*p^e ≤ s*s → s*s < 3*p^e → False := by
  let L := (List.range K).flatMap fun i ↦ (List.range K).map fun j ↦ (i+1,j+1)
  have hL : ∀ v ∈ L, 0 < v.1 ∧ 0 < v.2 := by
    intro v hv
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hi
    rw [← hj]
    exact ⟨Nat.succ_pos i,Nat.succ_pos j⟩
  obtain ⟨B,r,T,hB,hE,hr,hP⟩ := finite_formula_obstruction L hL
  refine ⟨B,r,max T (4*K+5),hB,hE,hr,?_⟩
  intro s hs hsMod d m p e hd hd4 hm0 hm hn hp hp8 hOrd he hlo hhi
  let _ : Fact p.Prime := ⟨hp⟩
  have hdK : K ≤ d := by
    by_contra! H
    have hM := Nat.mul_le_mul (show 2*d ≤ 2*K by omega) hm
    have hS : K+1 ≤ s := by omega
    have hSq := Nat.mul_le_mul hS hS
    have hS' : 2*K+1 ≤ s := by omega
    have hSq' := Nat.mul_le_mul hS' hS'
    nlinarith
  obtain ⟨t,ht,_,hl,_,_⟩ := even_order_quotient_placement (by omega)
    hd4 (by omega) hn hp8 hOrd he hlo hhi
  have ht0 : 0 < t := by
    by_contra! h
    have htEq : t=0 := by omega
    simp [htEq] at ht
    exact hp.ne_one ht
  have hMem : (t,m) ∈ L := by
    apply List.mem_flatMap.mpr
    refine ⟨t-1, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
    exact ⟨m-1,List.mem_range.mpr (by omega),by
      rw [show t-1+1=t by omega, show m-1+1=m by omega]⟩
  apply hP s (by omega) hsMod (t,m) hMem p _ hp
  change m*p = t*(s*s)+t+m
  rw [ht, show t*(s*s)+t+m = t*(s*s+1)+m by ring, hn]
  ring

/-- Every residue class modulo a positive modulus intersects the strict
third quarter at arbitrarily high square roots. -/
theorem high_square_in_progression {B r T : ℕ} (hB : 0 < B) :
    ∃ s j : ℕ, T ≤ s ∧ s ≡ r [MOD B] ∧
      6*2^(2*j+4) < 4*(s*s) ∧ 4*(s*s) < 7*2^(2*j+4) := by
  let j := 4*(B+r)+T
  let R := (2 : ℕ)^j
  let L := 5*R
  let s := r+B*(L/B+1)
  have hR : j < R := Nat.lt_two_pow_self
  have hBnd : 4*(B+r) < R := by dsimp [j] at hR; omega
  have hR0 : 0 < R := by omega
  have hrem := Nat.mod_lt L hB
  have hdiv := Nat.mod_add_div L B
  have hlow : L ≤ s := by
    change L ≤ r+B*(L/B+1)
    rw [Nat.mul_add,mul_one]
    omega
  have hhigh : s ≤ L+B+r := by
    change r+B*(L/B+1) ≤ L+B+r
    rw [Nat.mul_add,mul_one]
    omega
  have hRlow : 5*R ≤ s := hlow
  have hRhi : 4*s ≤ 21*R := by
    change s ≤ 5*R+B+r at hhigh
    omega
  have hscale : (2 : ℕ)^(2*j+4) = 16*(R*R) := by
    unfold R
    rw [show 2*j+4 = j+j+4 by omega, pow_add,pow_add]
    ring
  have hL2 := Nat.mul_le_mul hRlow hRlow
  have hU2 := Nat.mul_le_mul hRhi hRhi
  have hR2 : 0 < R*R := Nat.mul_pos hR0 hR0
  have hT : T ≤ s := by dsimp [j] at hR; omega
  have hMod : s ≡ r [MOD B] := by
    change (r+B*(L/B+1)) % B = r % B
    simp
  refine ⟨s,j,hT,hMod,?_,?_⟩ <;> rw [hscale] <;> nlinarith

theorem arbitrarily_large_q3_without_bounded_even_quotients (K X : ℕ) :
    ∃ s j : ℕ, X ≤ s ∧ Odd s ∧
      6*2^(2*j+4) < 4*(s*s) ∧ 4*(s*s) < 7*2^(2*j+4) ∧
      ∀ d m p e, 5 ≤ d → d % 4 = 1 → 1 ≤ m → m ≤ K →
        s*s+1 = 2*d*m → p.Prime → p % 8 = 3 →
        orderOf (2 : ZMod p) = 2*d → 1 ≤ e →
        2*p^e ≤ s*s → s*s < 3*p^e → False := by
  obtain ⟨B,r,T,hB,hE,hr,hF⟩ := bounded_even_quotient_obstruction K
  obtain ⟨s,j,hs,hmod,hlo,hhi⟩ :=
    high_square_in_progression (r:=r) (T:=max X T) hB
  have hOdd : Odd s := by
    have h := hmod.of_dvd (even_iff_two_dvd.mp hE)
    change s % 2 = r % 2 at h
    exact Nat.odd_iff.mpr (h.trans (Nat.odd_iff.mp hr))
  exact ⟨s,j,by omega,hOdd,hlo,hhi,hF s (by omega) hmod⟩

end Yamamura.Research.PrimitivePlacementCRT
