module

public import Yamamura.Research.RamifiedFifthBothEnd
import Mathlib.Tactic

public noncomputable section

namespace Yamamura.Research.ElevenFifthActualFull

open Polynomial
open ElevenFifthLinearCubeEnd ElevenFifthCubeEnd
open RamifiedFifthCubeEnd RamifiedFifthSplitEnd RamifiedFifthBothEnd

private theorem exact_decompose (s : ℕ) (hs : 0<s) :
    ∃ k t : ℕ, s=11^k*t ∧ 0<t ∧ ¬11∣t := by
  let k := s.factorization 11
  have h0 : s≠0 := hs.ne'
  have hp : Nat.Prime 11 := by decide
  have hk : 11^k∣s := (hp.pow_dvd_iff_le_factorization h0).2 le_rfl
  obtain ⟨t,ht⟩ := hk
  have ht0 : t≠0 := by intro hz; apply h0; simp [ht,hz]
  have hmul := congrArg (fun n : ℕ => n.factorization 11) ht
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) ht0,Finsupp.add_apply,
    Nat.factorization_pow_self hp] at hmul
  have hval : t.factorization 11=0 := by change k=k+t.factorization 11 at hmul; omega
  have hnot : ¬11∣t := by
    intro h
    have hh := (hp.pow_dvd_iff_le_factorization ht0).1 (show 11^1∣t by simpa using h)
    omega
  exact ⟨k,t,ht,Nat.pos_of_ne_zero ht0,hnot⟩

private theorem no_endpoint_square (s e : ℕ) : s^2≠5*11^e := by
  intro h
  have h5 : Nat.Prime 5 := by decide
  have h5f : (5:ℕ).factorization 5=1 := by
    simpa only [pow_one] using (Nat.factorization_pow_self (n:=1) h5)
  have hh := congrArg (fun t : ℕ => t.factorization 5) h
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_mul (by decide) (pow_ne_zero _ (by decide)),Finsupp.add_apply,
    h5f,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣11),mul_zero,add_zero] at hh
  omega

/-- All nonsquare cases of the exact fifth-band 11-adic criterion,
with no assumption of tame degree. This is about the true rational
discriminant; it does not assert nonsquareness in the other digits. -/
theorem discr_nonsquare_fifth (s e : ℕ) (he : 1≤e) (hs : s%2=1)
    (hlo : 5*11^e≤s^2) (hhi : s^2<6*11^e)
    (hc : 5∣s ∨ (3∣s ∧
      let b := s^2/11^(e-1)-55
      b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=5 ∨ b=6 ∨ b=9 ∨ b=10)) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  have he2 : 2≤e := by
    by_contra! h
    have hh : e=1 := by omega
    subst e
    have hl : 55≤s*s := by simpa [pow_two] using hlo
    have hu : s*s<66 := by simpa [pow_two] using hhi
    have hLo : 8≤s := by nlinarith
    have hHi : s≤8 := by nlinarith
    omega
  by_cases h11 : s%11=0
  · obtain ⟨k,t,hst,ht,ht11⟩ := exact_decompose s (by omega)
    have hk : 0<k := by
      by_contra! h
      have hk0 : k=0 := by omega
      subst k
      simp only [pow_zero,one_mul] at hst
      exact ht11 (hst ▸ Nat.dvd_of_mod_eq_zero h11)
    let a := 2*k
    let m := t^2
    have hFact : s^2=m*11^a := by
      conv_lhs => rw [hst,pow_two,mul_mul_mul_comm,← pow_two,← pow_two]
      rw [← pow_mul,Nat.mul_comm k 2,mul_comm]
    have hq : 0<11^e := by positivity
    have ha : a+1≤e := by
      by_contra! h
      have hd : 11^e∣s^2 := by rw [hFact]; exact dvd_mul_of_dvd_right (pow_dvd_pow 11 (by omega)) _
      have hl : 5≤s^2/11^e := (Nat.le_div_iff_mul_le hq).2 hlo
      have hu : s^2/11^e<6 := (Nat.div_lt_iff_lt_mul hq).2 hhi
      have hh : s^2/11^e=5 := by omega
      apply no_endpoint_square s e
      simpa only [hh] using (Nat.div_mul_cancel hd).symm
    have equiv_dvd (p : ℕ) (hp : p.Prime) (hp11 : ¬p∣11) : p∣s ↔ p∣t := by
      rw [hst]
      constructor
      · intro h
        rcases hp.dvd_mul.mp h with h|h
        · exact False.elim (hp11 (hp.dvd_of_dvd_pow h))
        · exact h
      · exact fun h => dvd_mul_of_dvd_right h _
    have htodd : t%2=1 := by
      have h2 := equiv_dvd 2 (by decide) (by decide)
      simp only [Nat.dvd_iff_mod_eq_zero,hs] at h2
      omega
    have hm11 : m%11≠0 := by
      rw [ne_eq,← Nat.dvd_iff_mod_eq_zero]
      intro h
      exact ht11 ((show Nat.Prime 11 by decide).dvd_of_dvd_pow h)
    by_cases h3 : 3∣t
    · let r := m/3
      have hmr : 3*r=m := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel (h3.trans (dvd_pow_self t (by decide)))
      have hr : 3≤r := by
        have ht3 := Nat.le_of_dvd ht h3
        have hm3 : 9≤m := by change 3^2≤t^2; gcongr
        omega
      have hr11 : r%11≠0 := by
        rw [ne_eq,← Nat.dvd_iff_mod_eq_zero]
        intro hd
        exact hm11 (Nat.mod_eq_zero_of_dvd (hmr ▸ dvd_mul_of_dvd_right hd 3))
      have hn : s^2=3*r*11^a := by rw [hmr]; exact hFact
      by_cases h5 : 5∣s
      · have ht5 := (equiv_dvd 5 (by decide) (by decide)).mp h5
        have hm5 : 5∣m := ht5.trans (dvd_pow_self t (by decide))
        rw [← hmr] at hm5
        have hr5 : 5∣r := ((show Nat.Prime 5 by decide).dvd_mul.mp hm5).resolve_left (by decide)
        exact discr_nonsquare_fifth_ramified_both s e a r he2 (by dsimp [a]; omega) ha hs hn
          (by omega) hr5 hr11 hlo hhi
      · have hr5 : r%5≠0 := by
          rw [ne_eq,← Nat.dvd_iff_mod_eq_zero]
          intro hd
          have hm5 : 5∣m := hmr ▸ dvd_mul_of_dvd_right hd 3
          exact h5 ((equiv_dvd 5 (by decide) (by decide)).mpr
            ((show Nat.Prime 5 by decide).dvd_of_dvd_pow hm5))
        have hmod : m%2=1 := by
          change t^2%2=1
          rw [pow_two,Nat.mul_mod,htodd]
        have hrOdd : r%2=1 := by omega
        have hQ : 0<11^(e-1) := by positivity
        have hQe : 11^e=11*11^(e-1) := by rw [← pow_succ',Nat.sub_add_cancel he]
        have hBL : 55≤s^2/11^(e-1) := (Nat.le_div_iff_mul_le hQ).2 (by rw [hQe] at hlo; omega)
        have hBH : s^2/11^(e-1)<66 := (Nat.div_lt_iff_lt_mul hQ).2 (by rw [hQe] at hhi; omega)
        let b : Fin 11 := ⟨s^2/11^(e-1)-55,by omega⟩
        have hb : 55+b.val=s^2/11^(e-1) := by dsimp [b]; omega
        exact discr_nonsquare_fifth_ramified_cube s e a r he2 (by dsimp [a]; omega) ha hs hn
          hr hrOdd hr5 hr11 hlo hhi b hb (hc.resolve_left h5).2
    · have h3s : ¬3∣s := fun h => h3 ((equiv_dvd 3 (by decide) (by decide)).mp h)
      have h5 := hc.resolve_right (fun h => h3s h.1)
      have hm5 : 5∣m :=
        ((equiv_dvd 5 (by decide) (by decide)).mp h5).trans (dvd_pow_self t (by decide))
      have hm3 : m%3=1 := by
        rw [Nat.dvd_iff_mod_eq_zero] at h3
        have hr : t%3=1 ∨ t%3=2 := by omega
        change t^2%3=1
        rw [pow_two,Nat.mul_mod]
        rcases hr with hh|hh <;> rw [hh]
      exact discr_nonsquare_fifth_ramified_split_only s e a m he (by dsimp [a]; omega) ha hs
        hFact (by dsimp [m]; positivity) hm3 hm5 hm11 hlo hhi
  · rcases hc with h5|hc
    · exact discr_nonsquare_fifth_of_five s e he hs h5 h11 hlo hhi
    · by_cases h5 : 5∣s
      · exact discr_nonsquare_fifth_of_five s e he hs h5 h11 hlo hhi
      · exact discr_nonsquare_fifth_cube_unit s e he2 hs hc.1
          (by rwa [ne_eq,← Nat.dvd_iff_mod_eq_zero]) h11 hlo hhi hc.2

end Yamamura.Research.ElevenFifthActualFull
