import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

namespace Yamamura.Research.AllInflatedPacketRank

/-- The factor of a cubic inflation, valid before specializing the field. -/
def cubicSeed {R : Type*} [Ring R] (x : R) : R := x*x-x+1

theorem cubic_split {R : Type*} [CommRing R] (x : R) :
    (x+1)*cubicSeed x = x^3+1 := by
  unfold cubicSeed
  ring

/-- At a prime outside 3, a vanishing cubic factor sends the next
coordinate to −1, where every later factor is the nonzero scalar 3. -/
theorem next_of_seed_zero {R : Type*} [CommRing R] (x : R)
    (h : cubicSeed x = 0) : x^3 = -1 := by
  have hz : x^3+1=0 := by rw [← cubic_split x, h, mul_zero]
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hz)

theorem seed_at_minus_one {R : Type*} [CommRing R] :
    cubicSeed (-1 : R) = 3 := by
  unfold cubicSeed
  ring

theorem iterate_stays_minus_one {R : Type*} [CommRing R] (k : ℕ) :
    ((fun x : R => x^3)^[k]) (-1) = -1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ring

/-- A 3-adic depth-one integer equal to one modulo 8 has an odd
factorization exponent at a prime other than 3. -/
theorem private_odd_prime_of_three_and_mod_eight {n : ℕ}
    (hn : 0<n) (h3 : 3 ∣ n) (h9 : ¬9 ∣ n) (h8 : n%8=1) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ Odd (n.factorization p) := by
  by_contra h
  have he : ∀ p : ℕ, p.Prime → p≠3 → Even (n.factorization p) := by
    intro p hp hp3
    by_contra odd
    exact h ⟨p,hp,hp3,Nat.not_even_iff_odd.mp odd⟩
  obtain ⟨k,rfl⟩ := h3
  have hk : k≠0 := by omega
  have hk3 : ¬3 ∣ k := by
    rintro ⟨z,hz⟩
    exact h9 ⟨z,by rw [hz]; omega⟩
  have sq : IsSquare k := Nat.isSquare_iff_even_factorization.mpr (by
    intro p hp
    by_cases h' : p=3
    · subst p
      rw [Nat.factorization_eq_zero_of_not_dvd hk3]
      exact ⟨0,rfl⟩
    · have hf : (3 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
        (fun hdiv => h' ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdiv))
      have ev := he p hp h'
      simpa [Nat.factorization_mul (by decide : (3:ℕ)≠0) hk, hf] using ev)
  obtain ⟨z,hz⟩ := sq
  have h8' : ((3*k : ℕ) : ZMod 8) = 1 := by
    have x := congrArg (fun v : ℕ => (v : ZMod 8)) h8
    simpa only [ZMod.natCast_mod, Nat.cast_one] using x
  have table : ∀ x : ZMod 8, 3*(x*x) ≠ 1 := by decide
  rw [hz] at h8'
  exact table (z : ZMod 8) (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h8')

/-- A zero cubic seed can never reappear at a later iterate
in characteristic other than 3. -/
theorem later_seed_nonzero {R : Type*} [CommRing R] (x : R) (k : ℕ)
    (hx : cubicSeed x = 0) (h3 : (3:R)≠0) :
    cubicSeed (((fun y : R => y^3)^[k]) (x^3)) ≠ 0 := by
  rw [next_of_seed_zero x hx, iterate_stays_minus_one, seed_at_minus_one]
  exact h3

def natCubicSeed (x : ℕ) : ℕ := x*(x-1)+1

theorem cast_natCubicSeed {R : Type*} [CommRing R] {x : ℕ} (hx : 1≤x) :
    (natCubicSeed x : R) = cubicSeed (x:R) := by
  simp only [natCubicSeed, cubicSeed, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub hx]
  ring

theorem cubic_residue_nine {x : ℕ} (hx : x%3=2) :
    cubicSeed (x : ZMod 9) = 3 := by
  let z : Fin 9 := ⟨x%9,Nat.mod_lt _ (by decide)⟩
  have table : ∀ v : Fin 9, v.val%3=2 → cubicSeed (v.val : ZMod 9)=3 := by decide
  have hz : z.val%3=2 := by
    change (x%9)%3=2
    rw [Nat.mod_mod_of_dvd x (by decide : 3∣9), hx]
  have h := table z hz
  change cubicSeed (↑(x%9) : ZMod 9)=3 at h
  simpa only [ZMod.natCast_mod] using h

theorem cubic_seed_has_private_odd_prime {x : ℕ}
    (hx : 1≤x) (h3 : x%3=2) (h8 : x%8=0) :
    ∃ p : ℕ, p.Prime ∧ p≠3 ∧ Odd ((natCubicSeed x).factorization p) := by
  have e9 : (natCubicSeed x : ZMod 9)=3 := by
    rw [cast_natCubicSeed hx, cubic_residue_nine h3]
  have m9 : natCubicSeed x % 9 = 3 := by
    have h : (3 : ZMod 9).val=3 := by decide
    simpa only [ZMod.val_natCast,h] using congrArg ZMod.val e9
  have e8 : (x : ZMod 8)=0 := by
    simpa only [ZMod.natCast_mod, Nat.cast_zero] using
      congrArg (fun z : ℕ => (z : ZMod 8)) h8
  have m8 : natCubicSeed x % 8 = 1 := by
    have c8 : (natCubicSeed x : ZMod 8)=1 := by
      rw [cast_natCubicSeed hx, e8]
      simp [cubicSeed]
    have h : (1 : ZMod 8).val=1 := by decide
    simpa only [ZMod.val_natCast,h] using congrArg ZMod.val c8
  have d3 : 3 ∣ natCubicSeed x := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_mod_of_dvd (natCubicSeed x) (by decide : 3∣9), m9]
  have d9 : ¬9 ∣ natCubicSeed x := by
    intro hn
    have h := Nat.mod_eq_zero_of_dvd hn
    rw [m9] at h
    omega
  exact private_odd_prime_of_three_and_mod_eight (by unfold natCubicSeed; omega) d3 d9 m8

/-- The old seed has a private odd exponent once its even depth at 3
is supplied and its dyadic residue is 3. -/
theorem old_seed_has_private_odd_prime {n : ℕ} (h8 : n%8=3)
    (h3 : Even (n.factorization 3)) :
    ∃ p : ℕ, p.Prime ∧ p≠3 ∧ Odd (n.factorization p) := by
  by_contra h
  have hs : IsSquare n := Nat.isSquare_iff_even_factorization.mpr (by
    intro p hp
    by_cases e : p=3
    · subst p
      exact h3
    · by_contra odd
      exact h ⟨p,hp,e,Nat.not_even_iff_odd.mp odd⟩)
  obtain ⟨z,hz⟩ := hs
  have hn : (n : ZMod 8)=3 := by
    have x := congrArg (fun v : ℕ => (v : ZMod 8)) h8
    simpa only [ZMod.natCast_mod, Nat.cast_ofNat] using x
  have table : ∀ x : ZMod 8, x*x≠3 := by decide
  rw [hz] at hn
  exact table (z : ZMod 8) (by simpa only [Nat.cast_mul] using hn)


private def seedMod (m a r : ℕ) : List ℕ :=
  let start := if m=1 then [] else [3*(Nat.powMod 2 m r+1)%r]
  start ++ (List.range (2*a)).map (fun j =>
    let x := Nat.powMod 2 (m*3^j) r
    (x*x+r-x+1)%r)

private def profile (m a r : ℕ) : ℕ :=
  (seedMod m a r).zipIdx.foldl (fun w (x,j) =>
    if Nat.powMod x ((r-1)/2) r==r-1 then w+2^j else w) 0

private def oddDot (k x y : ℕ) : Bool :=
  (List.range k).foldl (fun acc i => acc.xor (x.testBit i && y.testBit i)) false

private def fullRank (k : ℕ) (rows : List ℕ) : Bool :=
  (List.range' 1 (2^k-1)).all (fun x => rows.any (oddDot k x))

private def coreCheck (m a p : ℕ) (aux : List (ℕ × ℕ)) (rows : List ℕ) : Bool :=
  let n := m*p^(2*a)
  let Q := 2^n.log2
  decide (6*Q≤4*n ∧ 4*n<7*Q) &&
  aux.all (fun (r,e) => (p-3)%(r-1)==0 && (n/r^e)==2 && decide (r^e≤n ∧ n<r^(e+1))) &&
  (aux.map (fun u => profile m a u.1)) == rows &&
  fullRank (2*a+(if m=1 then 0 else 1)) rows

set_option maxRecDepth 8192 in
theorem actual_rank_six :
    coreCheck 1 3 2640888507403
      [(5,106),(41,46),(53,43),(89,38),(101,37),(131,35)]
      [63,21,17,61,43,30] = true := by decide

set_option maxRecDepth 8192 in
theorem actual_rank_five :
    coreCheck 9 2 7019231425504057763
      [(11,73),(53,44),(71,41),(89,39),(113,37)] [21,9,26,31,23] = true := by decide

example : coreCheck 1 1 113683 [(5,14),(41,6)] [3,1] = true := by decide

end Yamamura.Research.AllInflatedPacketRank
