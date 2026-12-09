module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section

open scoped NumberTheorySymbols

namespace Yamamura.Research.ThirdOffsetLocalAdmissibility

/-- This integer can be composite. The Jacobi formulas concern the
candidate before any prime-value assertion. -/
def candidate (r s : ℕ) : ℕ := (s^2+r)/4

theorem candidate_shift (r s M : ℕ) :
    candidate r (s+4*M)=candidate r s+(2*M*s+4*M^2) := by
  unfold candidate
  rw [show (s+4*M)^2+r=s^2+r+4*(2*M*s+4*M^2) by ring,
    Nat.add_mul_div_left _ _ (by decide : 0<4)]

private theorem odd_square_mod8 (s : ℕ) (hs : s%2=1) : s^2%8=1 := by
  have he : s%8=1 ∨ s%8=3 ∨ s%8=5 ∨ s%8=7 := by omega
  rw [pow_two, Nat.mul_mod]
  rcases he with h | h | h | h <;> rw [h]

theorem candidate_odd (r s : ℕ) (hr : r%8=3) (hs : s%2=1) :
    (candidate r s)%2=1 := by
  have h : (s^2+r)%8=4 := by rw [Nat.add_mod, odd_square_mod8 s hs, hr]
  unfold candidate
  omega

private theorem shift_mod (r s M D : ℕ) (hD : D∣M) :
    candidate r (s+4*M)%D=candidate r s%D := by
  have hd : D∣(2*M*s+4*M^2) := by
    obtain ⟨k,rfl⟩ := hD
    refine ⟨2*k*s+4*D*k^2,?_⟩
    ring
  rw [candidate_shift,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]

private theorem shift_mod4 (r s M : ℕ) (hs : s%2=1) (hM : M%2=1) :
    candidate r (s+4*M)%4=(candidate r s+2)%4 := by
  have hodd : (M*s)%2=1 := by rw [Nat.mul_mod,hM,hs]
  rw [candidate_shift]
  rw [show 2*M*s+4*M^2=2*(M*s)+4*M^2 by ring]
  omega

private theorem jacobi_cast_mod {p q D : ℕ} (h : p%D=q%D) : J(p | D)=J(q | D) := by
  apply jacobiSym.mod_left'
  exact_mod_cast h

/-- The square class of -39 is tested by an odd-modulus character.
The statement also holds for composite odd candidate values. -/
theorem frobenius_char_as_odd_modulus {p : ℕ} (hp : p%2=1) :
    J(-39 | p) = J(p | 39) := by
  rw [show (-39 : ℤ) = (-1)*39 by decide,jacobiSym.mul_left,jacobiSym.at_neg_one (Nat.odd_iff.mpr hp)]
  rcases Nat.odd_mod_four_iff.mp hp with hp1 | hp3
  · rw [ZMod.χ₄_nat_one_mod_four hp1,one_mul]
    exact jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 39) hp1
  · have h := jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 39%4=3) hp3
    change J(39 | p) = -J(p | 39) at h
    rw [ZMod.χ₄_nat_three_mod_four hp3,h,neg_one_mul,neg_neg]

/-- The half-period preserves the Frobenius branch. -/
theorem frobenius_char_shift (r s M : ℕ) (hr : r%8=3) (hs : s%2=1) (hM : 39∣M) :
    J(-39 | candidate r (s+4*M)) = J(-39 | candidate r s) := by
  rw [frobenius_char_as_odd_modulus (candidate_odd r (s+4*M) hr (by omega)),
    frobenius_char_as_odd_modulus (candidate_odd r s hr hs)]
  exact jacobi_cast_mod (shift_mod r s M 39 hM)

/-- For any positive odd seed D=3 mod 4, the half-period flips its sign.
The identity includes zeros; with coprime inputs it flips +1 and -1. -/
theorem seed_char_shift (r s M D : ℕ) (hr : r%8=3) (hs : s%2=1)
    (hM : M%2=1) (hD : D%4=3) (hdv : D∣M) :
    J(D | candidate r (s+4*M)) = -J(D | candidate r s) := by
  let p := candidate r s
  let q := candidate r (s+4*M)
  have hp : p%2=1 := candidate_odd r s hr hs
  have hq : q%2=1 := candidate_odd r _ hr (by omega)
  have he : q%4=(p+2)%4 := shift_mod4 r s M hs hM
  have hqp : J(q | D)=J(p | D) := jacobi_cast_mod (shift_mod r s M D hdv)
  have hoD : Odd D := Nat.odd_iff.mpr (by omega)
  change J(D | q) = -J(D | p)
  rcases Nat.odd_mod_four_iff.mp hp with hp1 | hp3
  · have hq3 : q%4=3 := by omega
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hD hq3,hqp,
      jacobiSym.quadratic_reciprocity_one_mod_four' hoD hp1]
  · have hq1 : q%4=1 := by omega
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hoD hq1,hqp,
      jacobiSym.quadratic_reciprocity_three_mod_four hD hp3, neg_neg]

/-- Exact polynomial when the root runs in a residue class modulo 8M. -/
def progressionCandidate (a r M t : ℕ) : ℕ :=
  candidate r a + 4*a*M*t + 16*M^2*t^2

theorem progressionCandidate_eq (a r M t : ℕ) :
    progressionCandidate a r M t = candidate r (a+8*M*t) := by
  unfold progressionCandidate candidate
  rw [show (a+8*M*t)^2+r=a^2+r+4*(4*a*M*t+16*M^2*t^2) by ring,
    Nat.add_mul_div_left _ _ (by decide : 0<4)]
  omega

/-- No fixed prime divisor. The values at 0, 1 and 2 already suffice:
if a prime divides all three it divides the second difference, 32M². -/
theorem no_fixed_prime_divisor (a r M : ℕ)
    (hgood : (candidate r a).Coprime (2*M)) {p : ℕ} (hp : p.Prime) :
    ∃ t≤2, ¬ p∣progressionCandidate a r M t := by
  by_contra! h
  have hz : p∣candidate r a := by simpa [progressionCandidate] using h 0 (by decide)
  have hs := Nat.dvd_add (h 2 (by decide)) (h 0 (by decide))
  have h2 := Nat.dvd_mul_left_of_dvd (h 1 (by decide)) 2
  have hdiff : progressionCandidate a r M 2 + progressionCandidate a r M 0 =
      2*progressionCandidate a r M 1+32*M^2 := by unfold progressionCandidate; ring
  rw [hdiff] at hs
  have hfactor := (Nat.dvd_add_iff_right h2).2 hs
  have hM : p∣2*M := by
    rcases hp.dvd_mul.mp hfactor with h32 | hm
    · have h32' : p∣2^5 := h32
      exact Nat.dvd_mul_right_of_dvd (hp.dvd_of_dvd_pow h32') M
    · exact Nat.dvd_mul_left_of_dvd (hp.dvd_of_dvd_pow hm) 2
  have hone := Nat.dvd_gcd hz hM
  rw [show (candidate r a).gcd (2*M)=1 from hgood] at hone
  exact hp.not_dvd_one hone

private theorem candidate_mul_four (r s : ℕ) (hr : r%8=3) (hs : s%2=1) :
    4*candidate r s=s^2+r := by
  have h : (s^2+r)%8=4 := by rw [Nat.add_mod, odd_square_mod8 s hs, hr]
  unfold candidate
  omega

private theorem candidate_mod39 (r s b : ℕ) (hr : r%8=3) (hs : s%2=1) (hb : b%2=1)
    (h : Nat.ModEq 39 s b) : Nat.ModEq 39 (candidate r s) (candidate r b) := by
  have hm := ((h.pow 2).add_right r).mul_left 10
  rw [← candidate_mul_four r s hr hs, ← candidate_mul_four r b hr hb,
    ← mul_assoc, ← mul_assoc] at hm
  have hun (n : ℕ) : Nat.ModEq 39 (40*n) n := by
    rw [show 40*n=39*n+n by ring]
    exact (Nat.modEq_modulus_mul_add_iff (a:=n) (b:=n) (c:=n) (n:=39)).2 (Nat.ModEq.refl n) |>.symm
  exact (hun _).symm.trans (hm.trans (hun _))

/-- Every Frobenius-compatible residue class modulo 39 can be extended
by CRT to avoid all primes dividing an arbitrary odd modulus M with 39∣M. -/
theorem extend_local_coprime (r b M : ℕ) (hr : r%8=3) (hM : M%2=1)
    (h39 : 39∣M) (hb : (b^2+r).Coprime 39) :
    ∃ s : ℕ, s%2=1 ∧ Nat.ModEq 39 s b ∧ (candidate r s).Coprime (2*M) := by
  let t := (2*M).primeFactors
  have hn : 2*M≠0 := by omega
  have hmem : ∀ p∈t, p.Prime := fun _ h ↦ (Nat.mem_primeFactors.mp h).1
  let val (l : ℕ) := if l=2 then 1 else if l=3 ∨ l=13 then b else if l∣r then 1 else 0
  obtain ⟨s,hs⟩ := Nat.chineseRemainderOfFinset val id t
    (fun p h ↦ (hmem p h).ne_zero)
    (fun p hp q hq hpq ↦ (Nat.coprime_primes (hmem p hp) (hmem q hq)).2 hpq)
  have h2mem : 2∈t := Nat.mem_primeFactors.mpr ⟨by decide,dvd_mul_right _ _,hn⟩
  have h3mem : 3∈t := Nat.mem_primeFactors.mpr
    ⟨by decide,Nat.dvd_mul_left_of_dvd ((by decide : 3∣39).trans h39) 2,hn⟩
  have h13mem : 13∈t := Nat.mem_primeFactors.mpr
    ⟨by decide,Nat.dvd_mul_left_of_dvd ((by decide : 13∣39).trans h39) 2,hn⟩
  have hodd : s%2=1 := by simpa [id,val,Nat.ModEq] using hs 2 h2mem
  have ha3 : Nat.ModEq 3 s b := by simpa [id,val] using hs 3 h3mem
  have ha13 : Nat.ModEq 13 s b := by simpa [id,val] using hs 13 h13mem
  have hroot : Nat.ModEq 39 s b :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 13)).1 ⟨ha3,ha13⟩
  refine ⟨s,hodd,hroot,Nat.coprime_of_dvd ?_⟩
  intro p hp hpc hpm
  have hp' : p∣s^2+r := by rw [← candidate_mul_four r s hr hodd]; exact Nat.dvd_mul_left_of_dvd hpc 4
  by_cases ht2 : p=2
  · subst p
    exact (by rw [Nat.dvd_iff_mod_eq_zero, candidate_odd r s hr hodd]; decide : ¬ 2∣candidate r s) hpc
  by_cases ht39 : p=3 ∨ p=13
  · have hd : p∣39 := by rcases ht39 with h|h <;> rw [h] <;> decide
    have hb' := ((hroot.pow 2).add_right r).dvd_iff hd |>.1 hp'
    have hone := Nat.dvd_gcd hb' hd
    rw [show (b^2+r).gcd 39=1 from hb] at hone
    exact hp.not_dvd_one hone
  · have hmp : p∈t := Nat.mem_primeFactors.mpr ⟨hp,hpm,hn⟩
    have hall : Nat.ModEq p s (if p∣r then 1 else 0) := by
      simpa [id,val,ht2,ht39] using hs p hmp
    have he := ((hall.pow 2).add_right r).dvd_iff (dvd_refl p) |>.1 hp'
    by_cases hpr : p∣r
    · simp only [ite_eq_left hpr, one_pow] at he
      exact hp.not_dvd_one ((Nat.dvd_add_iff_left hpr).2 he)
    · simp [hpr] at he


private theorem progression_mod (a r M t : ℕ) :
    Nat.ModEq (4*M) (progressionCandidate a r M t) (candidate r a) := by
  rw [show progressionCandidate a r M t = candidate r a + (a*t+4*M*t^2)*(4*M) by
    unfold progressionCandidate
    ring]
  exact (Nat.modEq_add_mul_modulus_iff.2 (Nat.ModEq.refl _)).symm

private theorem shift_mod_twoM (r s M : ℕ) :
    Nat.ModEq (2*M) (candidate r (s+4*M)) (candidate r s) := by
  rw [candidate_shift, show 2*M*s+4*M^2=(s+2*M)*(2*M) by ring]
  exact (Nat.modEq_add_mul_modulus_iff.2 (Nat.ModEq.refl _)).symm

private theorem coprime_of_modeq {x y m : ℕ} (h : Nat.ModEq m x y) (hy : y.Coprime m) :
    x.Coprime m := by
  apply Nat.coprime_of_dvd
  intro p hp hd hm
  have hpy := (h.dvd_iff hm).1 hd
  have hh := Nat.dvd_gcd hpy hm
  rw [show y.gcd m=1 from hy] at hh
  exact hp.not_dvd_one hh

/-- Given an admissible Frobenius residue modulo 39, select a progression
with constant negative seed sign and no fixed prime divisor. The output
does not assert any prime values of the progression polynomial. -/
theorem negative_progression (r b M D : ℕ) (ε : ℤ)
    (hr : r%8=3) (hM : M%2=1) (hd : D%4=3)
    (h39 : 39∣M) (hD : D∣M)
    (hbodd : b%2=1) (hb : (b^2+r).Coprime 39) (hε : J(-39 | candidate r b)=ε) :
    ∃ a : ℕ, a%2=1 ∧
      (∀ t, J(-39 | progressionCandidate a r M t)=ε ∧
        J(D | progressionCandidate a r M t)= -1) ∧
      (∀ p : ℕ, p.Prime → ∃ t≤2, ¬ p∣progressionCandidate a r M t) := by
  obtain ⟨s,hs,hsb,hc⟩ := extend_local_coprime r b M hr hM h39 hb
  have hfs : J(-39 | candidate r s)=ε := by
    rw [← hε, frobenius_char_as_odd_modulus (candidate_odd r s hr hs),
      frobenius_char_as_odd_modulus (candidate_odd r b hr hbodd)]
    exact jacobi_cast_mod (candidate_mod39 r s b hr hs hbodd hsb)
  have hcs : D.Coprime (candidate r s) :=
    (hc.coprime_dvd_right (hD.trans (dvd_mul_left M 2))).symm
  have hnonzero : J(D | candidate r s)=1 ∨ J(D | candidate r s)= -1 :=
    jacobiSym.eq_one_or_neg_one (by rw [Int.gcd_natCast_natCast]; exact hcs)
  have hex : ∃ a, a%2=1 ∧ (candidate r a).Coprime (2*M) ∧
      J(-39 | candidate r a)=ε ∧ J(D | candidate r a)= -1 := by
    rcases hnonzero with hp | hn
    · refine ⟨s+4*M,by omega,coprime_of_modeq (shift_mod_twoM r s M) hc,?_,?_⟩
      · rwa [frobenius_char_shift r s M hr hs h39]
      · rw [seed_char_shift r s M D hr hs hM hd hD,hp]
    · exact ⟨s,hs,hc,hfs,hn⟩
  obtain ⟨a,ha,hca,hfa,hda⟩ := hex
  refine ⟨a,ha,?_,fun p hp => no_fixed_prime_divisor a r M hca hp⟩
  intro t
  have hm := progression_mod a r M t
  have hodd : (progressionCandidate a r M t)%2=1 := by
    rw [(hm.of_dvd (show 2∣4*M from Nat.dvd_mul_right_of_dvd (by decide) M) :
      (progressionCandidate a r M t)%2=(candidate r a)%2)]
    exact candidate_odd r a hr ha
  have ht : Nat.ModEq (4*D) (progressionCandidate a r M t) (candidate r a) :=
    hm.of_dvd (Nat.mul_dvd_mul_left 4 hD)
  have h39m : Nat.ModEq 39 (progressionCandidate a r M t) (candidate r a) :=
    hm.of_dvd (Nat.dvd_mul_left_of_dvd h39 4)
  constructor
  · rw [← hfa, frobenius_char_as_odd_modulus hodd,
      frobenius_char_as_odd_modulus (candidate_odd r a hr ha)]
    exact jacobi_cast_mod h39m
  · rw [← hda, jacobiSym.mod_right' D (Nat.odd_iff.mpr hodd),
      jacobiSym.mod_right' D (Nat.odd_iff.mpr (candidate_odd r a hr ha))]
    rw [show (progressionCandidate a r M t)%(4*D)=(candidate r a)%(4*D) from ht]


/-- The integer trace from either signed-offset branch is 1 mod 8
from index two onward. Written generically so the Frobenius proof in
PR 349 is not needed as an import for this residue calculation. -/
theorem trace_mod_eight (u : ℕ → ℤ) (h0 : u 0=2) (h1 : u 1= -3)
    (hrec : ∀ j, u (j+2)= -3*u (j+1)-12*u j) (k : ℕ) (hk : 2≤k) :
    u k%8=1 := by
  have h2 : u 2= -15 := by have he := hrec 0; norm_num [h0,h1] at he ⊢; exact he
  have h3 : u 3=81 := by have he := hrec 1; norm_num [h1,h2] at he ⊢; exact he
  have hpair (i : ℕ) : u (i+2)%8=1 ∧ u (i+3)%8=1 := by
    induction i with
    | zero => norm_num [h2,h3]
    | succ i ih =>
      refine ⟨ih.2,?_⟩
      change u ((i+2)+2)%8=1
      rw [hrec, Int.sub_emod, Int.mul_emod (-3), Int.mul_emod 12, ih.2, ih.1]
      decide
  have he : k=k-2+2 := by omega
  conv_lhs => rw [he]
  exact (hpair (k-2)).1

/-- Both seed integers in PR 349's nonconstant branches are 7 mod 8. -/
theorem both_seeds_mod_eight (u : ℕ → ℤ) (h0 : u 0=2) (h1 : u 1= -3)
    (hrec : ∀ j, u (j+2)= -3*u (j+1)-12*u j) (k : ℕ) (hk : 3≤k) :
    (33*((6:ℤ)^k+2^k-u k))%8=7 ∧
      (33*((6:ℤ)^k+3^8*2^k-3^4*u k))%8=7 := by
  have ht := trace_mod_eight u h0 h1 hrec k (by omega)
  have hp (a : ℤ) (h : (a^3)%8=0) : (a^k)%8=0 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add,Int.mul_emod,h,zero_mul,Int.zero_emod]
  have h6 := hp 6 (by decide)
  have h2 := hp 2 (by decide)
  constructor
  · rw [Int.mul_emod 33,Int.sub_emod,Int.add_emod,h6,h2,ht]
    decide
  · rw [Int.mul_emod 33,Int.sub_emod,Int.add_emod,h6,Int.mul_emod (3^8),h2,
      Int.mul_emod (3^4),ht]
    decide

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

def localEulerCode (p x : ℕ) : ℤ :=
  if x%p=0 then 0 else if (x%p)^((p-1)/2)%p=1 then 1 else -1

private theorem legendreCode3Small (a : Fin 3) :
    legendreSym 3 (a.val : ℤ) = localEulerCode 3 a.val := by
  fin_cases a <;> norm_num [localEulerCode]

private theorem legendreCode13Small (a : Fin 13) :
    legendreSym 13 (a.val : ℤ) = localEulerCode 13 a.val := by
  fin_cases a <;> norm_num [localEulerCode]

private theorem code_period (a p : ℕ) : localEulerCode p (a%p) = localEulerCode p a := by
  simp only [localEulerCode,Nat.mod_mod]

theorem code39_eq (a : ℕ) : J(a | 39) = localEulerCode 3 a*localEulerCode 13 a := by
  change J(a | 3*13) = _
  rw [jacobiSym.mul_right a 3 13, jacobiSym.mod_left (a:ℤ) 3,
    jacobiSym.mod_left (a:ℤ) 13,← Int.natCast_mod a 3,← Int.natCast_mod a 13,
    ← jacobiSym.legendreSym.to_jacobiSym,← jacobiSym.legendreSym.to_jacobiSym,
    ← code_period a 3,← code_period a 13]
  rw [legendreCode3Small ⟨a%3,Nat.mod_lt _ (by decide)⟩,
    legendreCode13Small ⟨a%13,Nat.mod_lt _ (by decide)⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem available_finite :
    ∀ rr : Fin 39, ∀ z : Bool,
      (rr.val%13≠0 ∨ rr.val%3≠(if z then 2 else 0)) ↔
      ∃ ss : Fin 39,
        (ss.val^2+rr.val).Coprime 39 ∧
        localEulerCode 3 (10*(ss.val^2+rr.val))*localEulerCode 13 (10*(ss.val^2+rr.val)) =
          (if z then 1 else -1) := by
  decide +kernel

/-- The branch eligibility test is an exact finite check modulo 39.
When 13 does not divide r both branches are available. -/
theorem frobenius_base_exists (r : ℕ) (split : Bool) (hr : r%8=3)
    (h : r%13≠0 ∨ r%3≠(if split then 2 else 0)) :
    ∃ b : ℕ, b%2=1 ∧ (b^2+r).Coprime 39 ∧
      J(-39 | candidate r b) = (if split then 1 else -1) := by
  let rr : Fin 39 := ⟨r%39, Nat.mod_lt _ (by decide)⟩
  have hr3 : rr.val%3=r%3 := Nat.mod_mod_of_dvd _ (by decide)
  have hr13 : rr.val%13=r%13 := Nat.mod_mod_of_dvd _ (by decide)
  have h' : rr.val%13≠0 ∨ rr.val%3≠(if split then 2 else 0) := by rw [hr13,hr3]; exact h
  obtain ⟨ss,hg,hc⟩ := (available_finite rr split).1 h'
  let b := if ss.val%2=1 then ss.val else ss.val+39
  have hbo : b%2=1 := by dsimp [b]; split <;> omega
  have hsb : Nat.ModEq 39 b ss.val := by
    unfold b
    split
    · exact Nat.ModEq.refl _
    · change (ss.val+39)%39=ss.val%39
      rw [Nat.add_mod_right]
  have hrr : Nat.ModEq 39 r rr.val := by
    change r%39=(r%39)%39
    rw [Nat.mod_mod]
  have hn : Nat.ModEq 39 (b^2+r) (ss.val^2+rr.val) := (hsb.pow 2).add hrr
  have hbp : Nat.ModEq 39 (candidate r b) (10*(ss.val^2+rr.val)) := by
    have hh := hn.mul_left 10
    rw [← candidate_mul_four r b hr hbo, ← mul_assoc] at hh
    have h40 : Nat.ModEq 39 (40*candidate r b) (candidate r b) := by
      rw [show 40*candidate r b=39*candidate r b+candidate r b by ring]
      exact (Nat.modEq_modulus_mul_add_iff.2 (Nat.ModEq.refl _)).symm
    exact h40.symm.trans hh
  refine ⟨b,hbo,?_ ,?_⟩
  · unfold Nat.Coprime at *
    rw [hn.gcd_eq]
    exact hg
  · rw [frobenius_char_as_odd_modulus (candidate_odd r b hr hbo), jacobi_cast_mod hbp, code39_eq]
    exact hc

/-- An explicit local branch test suffices to select the progression. The
prime-values question for that progression is deliberately not assumed. -/
theorem negative_progression_of_available_branch (r M D : ℕ) (split : Bool)
    (hr : r%8=3) (hM : M%2=1) (hd : D%4=3) (h39 : 39∣M) (hD : D∣M)
    (h : r%13≠0 ∨ r%3≠(if split then 2 else 0)) :
    ∃ a : ℕ, a%2=1 ∧
      (∀ t, J(-39 | progressionCandidate a r M t)=(if split then 1 else -1) ∧
        J(D | progressionCandidate a r M t)= -1) ∧
      (∀ p : ℕ, p.Prime → ∃ t≤2, ¬ p∣progressionCandidate a r M t) := by
  obtain ⟨b,hb,hcop,hf⟩ := frobenius_base_exists r split hr h
  exact negative_progression r b M D _ hr hM hd h39 hD hb hcop hf


/-- An integer quadratic invariant replaces any complex-root argument for
the size of the trace. -/
theorem trace_sq_le (u : ℕ → ℤ) (h0 : u 0=2) (h1 : u 1= -3)
    (hrec : ∀ j, u (j+2)= -3*u (j+1)-12*u j) (k : ℕ) :
    (u k)^2≤4*12^k := by
  have energy (j : ℕ) :
      (u (j+1))^2+3*u (j+1)*u j+12*(u j)^2=39*12^j := by
    induction j with
    | zero => norm_num [h0,h1]
    | succ j ih =>
      change (u (j+2))^2+3*u (j+2)*u (j+1)+12*(u (j+1))^2=39*12^(j+1)
      rw [hrec j, pow_succ]
      linear_combination 12*ih
  nlinarith [energy k,sq_nonneg (2*u (k+1)+3*u k)]

/-- The two seed expressions are positive when the scaling cannot have
exactly the same square as the power of 3. -/
theorem positive_seed_core (u : ℕ → ℤ) (h0 : u 0=2) (h1 : u 1= -3)
    (hrec : ∀ j, u (j+2)= -3*u (j+1)-12*u j) (k : ℕ) (c : ℤ)
    (hk : (3 : ℤ)^k ≠ c^2) :
    0 < (6 : ℤ)^k + c^2*2^k-c*u k := by
  let A : ℤ := 6^k
  let B : ℤ := c^2*2^k
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hAB : A+B>0 := by omega
  have hne : A≠B := by
    intro he
    apply hk
    dsimp [A,B] at he
    rw [show (6 : ℤ)^k=3^k*2^k by rw [← mul_pow]; norm_num] at he
    exact mul_right_cancel₀ (by positivity : (2 : ℤ)^k ≠ 0) he
  have hdiff : 0<(A-B)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hABprod : A*B=c^2*12^k := by
    dsimp [A,B]
    rw [show (12 : ℤ)^k=6^k*2^k by rw [← mul_pow]; norm_num]
    ring
  have hid : (A+B)^2=(A-B)^2+4*(c^2*12^k) := by rw [← hABprod]; ring
  have hbound := mul_le_mul_of_nonneg_left (trace_sq_le u h0 h1 hrec k) (sq_nonneg c)
  have hlt : (c*u k)^2 < (A+B)^2 := by
    rw [mul_pow,hid]
    nlinarith
  change 0 < A+B-c*u k
  by_contra! hn
  have hle : A+B ≤ c*u k := by omega
  have he := mul_le_mul hle hle (le_of_lt hAB) (le_trans (le_of_lt hAB) hle)
  nlinarith

/-- In the actual two branches k is 7 mod 8, so k is neither 0 nor 8. -/
theorem both_seeds_positive (u : ℕ → ℤ) (h0 : u 0=2) (h1 : u 1= -3)
    (hrec : ∀ j, u (j+2)= -3*u (j+1)-12*u j) (k : ℕ) (hk : k%8=7) :
    0<33*((6:ℤ)^k+2^k-u k) ∧
      0<33*((6:ℤ)^k+3^8*2^k-3^4*u k) := by
  have hpow (m : ℕ) (hm : k≠m) : (3 : ℤ)^k≠3^m :=
    fun he ↦ hm ((pow_right_injective₀ (by decide : (0 : ℤ)<3) (by decide : (3 : ℤ)≠1)) he)
  constructor
  · have h := positive_seed_core u h0 h1 hrec k 1 (by simpa using hpow 0 (by omega))
    simp only [one_pow,one_mul] at h
    exact mul_pos (by decide) h
  · have h := positive_seed_core u h0 h1 hrec k (3^4) (by
      rw [← pow_mul]
      exact hpow 8 (by omega))
    rw [← pow_mul] at h
    exact mul_pos (by decide) h

end Yamamura.Research.ThirdOffsetLocalAdmissibility
