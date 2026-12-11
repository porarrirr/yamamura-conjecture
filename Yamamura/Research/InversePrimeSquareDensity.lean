module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.InversePrimeSquareDensity

section Pair
variable {F : Type*} [Field F]

section Character
variable [Fintype F] [DecidableEq F]

/-- Inverting a nonzero square in the geometric evaluation flips the quadratic sign. -/
theorem inverse_character (r z : F) (hr : r ≠ 1) (hz : z ≠ 0)
    (hminus : quadraticChar F (-1) = -1) :
    quadraticChar F (((z^2)⁻¹-1)/(r-1)) =
      -quadraticChar F ((z^2-1)/(r-1)) := by
  have he : ((z^2)⁻¹-1)/(r-1) = (-1)*(z⁻¹)^2*((z^2-1)/(r-1)) := by
    field_simp [hz, sub_ne_zero.mpr hr]
    ring
  rw [he,map_mul,map_mul,hminus,quadraticChar_sq_one' (inv_ne_zero hz)]
  ring

theorem opposite_angular_units (r z : F) (hr : r≠1) (hz : z≠0)
    (hminus : quadraticChar F (-1) = -1) :
    (quadraticChar F (((z^2)⁻¹-1)/(r-1)) = -1 ↔
      quadraticChar F ((z^2-1)/(r-1)) = 1) := by
  rw [inverse_character r z hr hz hminus]
  omega

end Character

theorem period_opposition (r : F) {d u v : ℕ} (hr : r≠0)
    (hp : r^d=1) (hs : d∣u+v) : r^u = (r^v)⁻¹ := by
  have h : r^u * r^v = 1 := by
    rw [← pow_add]
    obtain ⟨k,hk⟩ := hs
    rw [hk,pow_mul,hp,one_pow]
  apply (eq_div_iff (pow_ne_zero v hr)).mpr at h
  simpa only [one_div] using h

end Pair

/-- A permutation that negates signs exactly balances the two nonzero fibers. -/
theorem balanced_counts {α : Type*} [DecidableEq α]
    (A : Finset α) (σ : α ≃ α) (f : α → ℤ)
    (hA : ∀ x, x∈A ↔ σ x∈A) (hf : ∀ x, f (σ x) = -f x) :
    (A.filter (fun x => f x=1)).card = (A.filter (fun x => f x= -1)).card := by
  classical
  apply Finset.card_bij (fun x _ => σ x)
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(hA x).mp hx'.1, by rw [hf,hx'.2]⟩
  · intro x hx y hy he
    exact σ.injective he
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    refine ⟨σ.symm y, Finset.mem_filter.mpr ⟨(hA _).mpr ?_,?_⟩, σ.apply_symm_apply y⟩
    · simpa only [Equiv.apply_symm_apply] using hy'.1
    · have he := hf (σ.symm y)
      rw [σ.apply_symm_apply,hy'.2] at he
      omega

def powModFuel (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | f+1, e => if e=0 then 1%m else
      (powModFuel b m f (e/2)^2*b^(e%2))%m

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
    rw [powModFuel,ite_eq_right he,ih _ hf]
    calc
      _ = (((b^(e/2)%m)^2%m)*b^(e%2))%m := (Nat.mod_mul_mod ..).symm
      _ = _ := by
        rw [← Nat.pow_mod,Nat.mod_mul_mod,← pow_mul,← pow_add,
          show e/2*2+e%2=e by omega]

def seedPrimes : List ℕ :=
  [20136899,20137619,20137907,20138243,20139443,20140643,20140739,20144819]

def seedRow (q p : ℕ) : Bool :=
  let n := q*q
  let z := powModFuel (p-2) p 32 n
  let t := ((z+p-1)*(p-3))%p
  6*2^25 ≤ 4*n && 4*n < 7*2^25 && n/p == 2 && n%p != 0 &&
    powModFuel t p 32 ((p-1)/2) == p-1

set_option maxRecDepth 25000 in
set_option maxHeartbeats 9000000 in
theorem exact_seed_all_284 :
    (List.range 284).all (fun i => seedPrimes.any (seedRow (7095+2*i))) = true := by
  decide

theorem exact_seed_interval (q : ℕ) (h₁ : 6*2^25 ≤ 4*q^2) (h₂ : 4*q^2 < 7*2^25)
    (ho : q%2=1) :
    ∃ i < 284, q=7095+2*i := by
  have hlo : 7095≤q := by
    by_contra! hh
    have ht := Nat.pow_le_pow_left (show q≤7094 by omega) 2
    norm_num at ht h₁
    omega
  have hhi : q≤7662 := by
    by_contra! hh
    have ht := Nat.pow_le_pow_left (show 7663≤q by omega) 2
    norm_num at ht h₂
    omega
  exact ⟨(q-7095)/2,by omega,by omega⟩

theorem band_window (N n P : ℕ) (hmin : 4*P < 3*N) (hmax : 7*N < 12*P)
    (hnmin : 3*N ≤ 2*n) (hnmax : 4*n < 7*N) :
    2*P ≤ n ∧ n < 3*P := by omega

theorem seed_primes_prime (p : ℕ) (hp : p ∈ seedPrimes) : p.Prime := by
  simp [seedPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h <;> subst p <;> norm_num

theorem seed_exists_certificate (q : ℕ) (h₁ : 6*2^25 ≤ 4*q^2)
    (h₂ : 4*q^2 < 7*2^25) (ho : q%2=1) :
    ∃ p, p.Prime ∧ seedRow q p=true := by
  obtain ⟨i,hi,rfl⟩ := exact_seed_interval q h₁ h₂ ho
  have h := List.all_eq_true.mp exact_seed_all_284 i (List.mem_range.mpr hi)
  obtain ⟨p,hp,hrow⟩ := List.any_eq_true.mp h
  exact ⟨p,seed_primes_prime p hp,hrow⟩

end Yamamura.Research.InversePrimeSquareDensity
