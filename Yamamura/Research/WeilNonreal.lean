import Yamamura.Research.WeilSourceBridge
import Yamamura.Research.WeilSource.FromPNTPlus.ZetaBoundsCore
import Mathlib.Tactic.LinearCombination

/-! Real exceptional zeros in the nontrivial quadratic character enter with the
favourable sign. Only a nonreal, right-of-centre zero for one of the characters
used at the prescribed degree can prevent this version of the smooth test.
This does not postulate or import any zero-location theorem.

As defined in GlobalReduction.lean, NonsquareResidual n says that:
* n ≥ 53667, n % 4 = 1, n is composite and n is not a square;
* n * dyadicResidueMod8 n = 1 in ZMod 8;
* for every prime p and e ≥ 1 with p^e ≤ n < 2*p^e, the p-adic valuation
  of n is even, and if p ∤ n then n is a square modulo p;
* for every prime p ≥ 5 and e ≥ 1 with 2*p^e ≤ n < 3*p^e and p ∤ n,
  3*n*(2^n+1) is a square modulo p.
It does not assume that the discriminant is square. The implication
counterexample_forces_nonreal is restricted to degrees outside the squares
of the roots in OddSquare.Residual; counterexample_split treats all degrees.
No converse from the existence of an off-line zero is claimed. -/

noncomputable section
namespace Yamamura.Research.WeilNonreal

open Real MeasureTheory QuadraticCharacters NonsquareSmoothUpper CubicTest
  EffectiveGrhNonsquare GlobalReduction WeilNormalization

/-- The only open strip used in this reduction. No condition at all is imposed
on a real exceptional zero or on a zero of real part exactly one half. -/
def RightFree {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) : Prop :=
  ∀ z : ℂ, z.im ≠ 0 → 1/2 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z ≠ 0

/-- Modulus one, and precisely the Jacobi characters used by the first-band
argument. No odd, non-real-valued or imprimitive character is required. -/
def RestrictedZeros : Prop :=
  RightFree (1 : DirichletCharacter ℂ 1) ∧
  ∀ (d : ℕ) [NeZero d] (hd : 1 < d), Squarefree d → d % 4 = 1 →
    RightFree (jacobiCharacter d hd)

theorem restricted_of_all (hz : ZerosOnLine) : RestrictedZeros := by
  have h {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) : RightFree χ := by
    intro z _ hr hu hz'
    exact hr.ne (hz d χ z (by linarith) hu hz').symm
  exact ⟨h 1, fun _ _ _ _ _ => h _⟩

/-- Self-duality matters: the reflection uses the inverse character. -/
theorem reflect_zero {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) (he : χ.Even) (s : Zero χ) :
    DirichletCharacter.LFunction χ (1 - s.val) = 0 := by
  have hn0 : s.val ≠ 0 := fun e => s.property.1.ne' (by rw [e]; rfl)
  have hn1 : 1 - s.val ≠ 0 := sub_ne_zero.mpr fun e =>
    s.property.2.1.ne (by rw [← e]; rfl)
  have hΓ : DirichletCharacter.gammaFactor χ s.val ≠ 0 := by
    rw [he.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos s.property.1
  have hh := s.property.2.2
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (.inl hn0)] at hh
  have hΛ := (div_eq_zero_iff.mp hh).resolve_right hΓ
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (.inl hn1),
    hp.completedLFunction_one_sub, hq.inv, hΛ, mul_zero, zero_div]

theorem nonreal_on_line {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) (he : χ.Even)
    (hf : RightFree χ) (s : Zero χ) (him : s.val.im ≠ 0) :
    s.val.re = 1/2 := by
  have hs := s.property.1
  rcases lt_trichotomy s.val.re (1/2) with h | h | h
  · have hne : (1 - s.val).im ≠ 0 := by simpa using him
    exact (hf _ hne (by rw [Complex.sub_re, Complex.one_re]; linarith)
      (by rw [Complex.sub_re, Complex.one_re]; linarith) (reflect_zero χ hp hq he s)).elim
  · exact h
  · exact (hf _ him h s.property.2.1 s.property.2.2).elim

/-- Euler–Maclaurin at N = 1 bounds the tail in absolute value by one.
On [1/2,1), the remaining term 1/2 - 1/(1-x) is at most -3/2. -/
theorem zeta_real_half {x : ℝ} (hx : 1/2 ≤ x) (hu : x < 1) :
    riemannZeta (x : ℂ) ≠ 0 := by
  have h0 : 0 < x := by linarith
  have h0' : (x : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h1' : (x : ℂ) ≠ 1 := by exact_mod_cast hu.ne
  let I : ℂ := ∫ u in Set.Ioi (1 : ℝ),
    (⌊u⌋ + 1/2 - u) / (u : ℂ) ^ ((x : ℂ) + 1)
  have hI : ‖I‖ ≤ 1/x := by
    simpa only [I, Nat.cast_one, Complex.ofReal_zero, zero_mul, add_zero, Real.one_rpow]
      using ZetaBnd_aux1b 1 (by decide) (t := 0) h0
  have htail : ‖(x : ℂ) * I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_of_nonneg h0.le]
    exact (mul_le_mul_of_nonneg_left hI h0.le).trans_eq (by field_simp)
  intro h
  have hmain := Zeta0EqZeta (N := 1) (s := (x : ℂ)) (by decide) h0 h1'
  rw [h, riemannZeta0] at hmain
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Complex.zero_cpow h0', Complex.one_cpow, div_zero, div_one, zero_add] at hmain
  have eq : (x : ℂ) * I = ((1/(1-x) - 1/2 : ℝ) : ℂ) := by
    push_cast
    dsimp [I]
    linear_combination hmain
  rw [eq, Complex.norm_real, Real.norm_eq_abs] at htail
  have hl : 2 ≤ 1 / (1-x) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  linarith [le_abs_self (1/(1-x) - 1/2)]

theorem zeta_real_strip {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    riemannZeta (x : ℂ) ≠ 0 := by
  rcases le_or_gt (1/2 : ℝ) x with h | h
  · exact zeta_real_half h hu
  intro hz
  have hn : ∀ n : ℕ, (x : ℂ) ≠ -n := by
    intro n h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  apply zeta_real_half (x := 1 - x) (by linarith) (by linarith)
  rw [Complex.ofReal_sub, Complex.ofReal_one, riemannZeta_one_sub hn
    (by exact_mod_cast hu.ne), hz, mul_zero]

theorem trivial_zero_on_line (hf : RightFree (1 : DirichletCharacter ℂ 1))
    (s : Zero (1 : DirichletCharacter ℂ 1)) : s.val.re = 1/2 := by
  apply nonreal_on_line _ DirichletCharacter.isPrimitive_one_level_one
    (fun x => Or.inr (Or.inl (one_val x))) DirichletCharacter.even_one hf s
  intro hi
  have heq : (s.val.re : ℂ) = s.val := by
    apply Complex.ext <;> simp [hi]
  have hz : riemannZeta s.val = 0 :=
    (congrFun (DirichletCharacter.LFunction_modOne_eq (χ := 1)) s.val).symm.trans s.property.2.2
  exact zeta_real_strip s.property.1 s.property.2.1 ((congrArg riemannZeta heq).trans hz)

/-- The multiplicity is included, not replaced by one. No assumption of simple
zeros, non-vanishing of the test transform, or reflection pairing is used. -/
theorem real_term_nonneg {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (f : ℝ → ℝ) (h : ∀ x, 0 ≤ f x) (s : Zero χ) (hi : s.val.im = 0) :
    0 ≤ zeroTerm χ f s := by
  have hs : s.val - 1/2 = ((s.val.re - 1/2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hi]
  unfold zeroTerm
  apply mul_nonneg (Nat.cast_nonneg _)
  rw [hs, laplace]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_exp, integral_complex_ofReal,
    Complex.ofReal_re]
  exact integral_nonneg fun x => mul_nonneg (exp_pos _).le (h x)

theorem real_terms_favourable {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (s : Zero χ) (hi : s.val.im = 0) (t : ℝ) :
    0 ≤ zeroTerm χ spline s ∧ 0 ≤ zeroTerm χ (pair t) s :=
  ⟨real_term_nonneg χ _ (fun x => (spline_bounds x).1) s hi,
    real_term_nonneg χ _ (fun x =>
      add_nonneg (spline_bounds (x-t)).1 (spline_bounds (x+t)).1) s hi⟩

theorem critical_term {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (t : ℝ) (s : Zero χ) (hs : s.val.re = 1/2) :
    |zeroTerm χ (pair t) s| ≤ 2 * zeroTerm χ spline s := by
  have he : s.val - 1/2 = (s.val.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hs]
  unfold zeroTerm
  rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (laplace_pair_imag _ _) (Nat.cast_nonneg _)

/-- Only the upper comparison is used for the pole-bearing character. -/
theorem trivial_upper (hf : RightFree (1 : DirichletCharacter ℂ 1)) (t : ℝ) :
    rhs (1 : DirichletCharacter ℂ 1) (pair t) ≤
      2 * rhs (1 : DirichletCharacter ℂ 1) spline := by
  have h := compactWeil436port 1 1 DirichletCharacter.isPrimitive_one_level_one
    (fun x => Or.inr (Or.inl (one_val x))) DirichletCharacter.even_one
  exact hasSum_le (fun s =>
    (abs_le.mp (critical_term _ t s (trivial_zero_on_line hf s))).2)
    (h (pair t) (pair_C2 _) (pair_compact _) (pair_even _))
    ((h spline spline_C2 spline_compact spline_neg).mul_left 2)

/-- The lower comparison for the nontrivial character works even in the
presence of real exceptional zeros of arbitrary analytic multiplicity. -/
theorem quadratic_lower {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) (he : χ.Even)
    (hf : RightFree χ) (t : ℝ) :
    -2 * rhs χ spline ≤ rhs χ (pair t) := by
  have h := compactWeil436port d χ hp hq he
  refine hasSum_le ?_ ((h spline spline_C2 spline_compact spline_neg).mul_left (-2))
    (h (pair t) (pair_C2 _) (pair_compact _) (pair_even _))
  intro s
  change -2 * zeroTerm χ spline s ≤ zeroTerm χ (pair t) s
  by_cases him : s.val.im = 0
  · obtain ⟨hl,hr⟩ := real_terms_favourable χ s him t
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hl) hr
  rw [neg_mul]
  exact (abs_le.mp (critical_term χ t s (nonreal_on_line χ hp hq he hf s him))).1

/-- Only the two selected characters for this fixed d occur here. -/
theorem local_mass {d n : ℕ} [NeZero d] (hd : 1 < d) (hs : Squarefree d)
    (h4 : d % 4 = 1) (hdn : d ≤ n)
    (hζ : RightFree (1 : DirichletCharacter ℂ 1))
    (hχ : RightFree (jacobiCharacter d hd)) :
    (5/36 : ℝ) * √(n : ℝ) - (9 + (2/3)*log (n : ℝ)) ≤ 9/8 * mass d n := by
  have hn : 2 ≤ n := by omega
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  have h0 := trivial_upper hζ (shift n)
  have h1 := quadratic_lower (jacobiCharacter d hd)
    (jacobiCharacter_isPrimitive hd hs ho) (jacobiCharacter_isQuadratic hd)
    (jacobiCharacter_even hd h4) hχ (shift n)
  simp only [rhs, ite_true, Nat.cast_one, log_one, centered_vanish, shift_zero hn,
    spline_zero, show d ≠ 1 by omega, ite_false] at h0 h1
  have hπ : 0 ≤ log π := log_nonneg (by linarith [Real.pi_gt_three])
  have hdn' := log_le_log (show (0:ℝ) < d by exact_mod_cast (show 0 < d by omega))
    (show (d:ℝ) ≤ n by exact_mod_cast hdn)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hshift : (5/36:ℝ) * √(n:ℝ) ≤ 2 * (laplace (pair (shift n)) (1/2)).re :=
    shifted_pole_ge hnR
  linarith only [h0,h1,hπ,hdn',hshift,archTerm_le,pole_bounds.2,primeSum_upper hd hn]

theorem local_prime {d n : ℕ} [NeZero d] (hd : 1 < d) (hs : Squarefree d)
    (h4 : d % 4 = 1) (hdn : d ≤ n) (hn : 48400 ≤ n)
    (hζ : RightFree (1 : DirichletCharacter ℂ 1))
    (hχ : RightFree (jacobiCharacter d hd)) :
    ∃ p : ℕ, p.Prime ∧ n < 2*p ∧ p < n ∧ jacobiSym (p : ℤ) d ≠ 1 := by
  by_contra! h
  have hu := mass_le_log (show 0 < n by omega) h
  have hl := local_mass hd hs h4 hdn hζ hχ
  linarith [cutoff (n : ℝ) (by exact_mod_cast hn)]

theorem local_witness {d n t : ℕ} [NeZero d] (hd : 1 < d) (hs : Squarefree d)
    (hd4 : d % 4 = 1) (hdn : d ≤ n) (hndt : n = d * t^2) (hn : 48400 ≤ n)
    (hζ : RightFree (1 : DirichletCharacter ℂ 1))
    (hχ : RightFree (jacobiCharacter d hd)) :
    ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧ ¬ IsSquare (n : ZMod p) := by
  obtain ⟨p,hp,hl,hu,hj⟩ := local_prime hd hs hd4 hdn hn hζ hχ
  have hgt : n / 2 < p := by omega
  have hp2 : p ≠ 2 := by omega
  have hndvd : ¬ p ∣ n := not_dvd_of_gt_half_lt hp hgt hu
  have hddvd : ¬ p ∣ d := fun h => hndvd (hndt ▸ dvd_mul_of_dvd_left h _)
  have htdvd : ¬ p ∣ t := fun h => hndvd (hndt ▸ dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,hgt,hu,fun hsq => hj ?_⟩
  have hsq_d : IsSquare (d : ZMod p) := by
    have ht0 : (t : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    obtain ⟨r,hr⟩ := hsq
    refine ⟨r / (t : ZMod p), ?_⟩
    rw [hndt, Nat.cast_mul, Nat.cast_pow] at hr
    rw [div_mul_div_comm, ← hr, ← pow_two, mul_div_cancel_right₀ _ (pow_ne_zero _ ht0)]
  have hd0 : ((d : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact hddvd
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (hp.odd_of_ne_two hp2) hd4,
    ← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_one_iff p hd0).mpr (by simpa using hsq_d)

def BadZero {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) : Prop :=
  ∃ z : ℂ, z.im ≠ 0 ∧ 1/2 < z.re ∧ z.re < 1 ∧ DirichletCharacter.LFunction χ z = 0

theorem not_rightFree_iff {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) :
    ¬ RightFree χ ↔ BadZero χ := by
  unfold RightFree BadZero
  push Not
  rfl

def BadJacobi (d : ℕ) (hd : 1 < d) : Prop :=
  let _ : NeZero d := ⟨by omega⟩
  BadZero (jacobiCharacter d hd)

/-- Unconditional pointwise obstruction: an arithmetic residual at n can only
occur in the presence of a specific *nonreal* off-line zero on the right. -/
theorem residual_obstruction {n : ℕ} (hr : NonsquareResidual n) :
    ∃ (d t : ℕ) (hd : 1 < d), n = d * t^2 ∧ Squarefree d ∧ d % 4 = 1 ∧
      (BadZero (1 : DirichletCharacter ℂ 1) ∨ BadJacobi d hd) := by
  obtain ⟨hn,h4,_,hns,_,h1,_⟩ := hr
  obtain ⟨d,t,hndt,hs,hd,hd4,hdn⟩ := exists_squarefree_part_mod_four h4 hns
  let _ : NeZero d := ⟨by omega⟩
  refine ⟨d,t,hd,hndt,hs,hd4,?_⟩
  by_cases hζ : RightFree (1 : DirichletCharacter ℂ 1)
  · right
    apply (not_rightFree_iff (jacobiCharacter d hd)).mp
    intro hχ
    obtain ⟨p,hp,hl,hu,hnsq⟩ := local_witness hd hs hd4 hdn hndt (by omega) hζ hχ
    exact hnsq ((h1 p 1 hp le_rfl (by simpa using hu.le)
      (by rw [pow_one]; omega)).2 (not_dvd_of_gt_half_lt hp hl hu))
  exact Or.inl ((not_rightFree_iff _).mp hζ)

theorem no_residual (hz : RestrictedZeros) {n : ℕ} : ¬ NonsquareResidual n := by
  intro hr
  obtain ⟨d,t,hd,_,hs,h4,h⟩ := residual_obstruction hr
  let _ : NeZero d := ⟨by omega⟩
  rcases h with h|h
  · exact ((not_rightFree_iff _).mpr h) hz.1
  exact ((not_rightFree_iff (jacobiCharacter d hd)).mpr h) (hz.2 d hd hs h4)

theorem sym_nonsquare (hz : RestrictedZeros) {n : ℕ} (hn : 0 < n) (hns : ¬ IsSquare n) :
    Symmetric n :=
  symmetric_nonsquare_outside hn hns (no_residual hz)

theorem residual_equivalence (hz : RestrictedZeros) :
    Yamamura.conjecture ↔
      ∀ m : ℕ, OddSquare.Residual m → ¬ IsSquare (truncatedLog (m^2)).discr := by
  rw [conjecture_iff_residuals]
  exact ⟨And.right, fun h => ⟨fun _ hr => (no_residual hz hr).elim, h⟩⟩

theorem conditional_target (hz : RestrictedZeros) (hW : OddSquare.ResidualWitness) :
    Yamamura.conjecture :=
  (residual_equivalence hz).mpr
    (OddSquare.symmetric_iff_residual.mp (OddSquare.symmetric_of_conductor_witness hW))

/-- No unconditional reduction of *odd-square* counterexamples to zeros is made.
At any failed positive degree the discriminant is a rational square, and either
the degree is the square of a residual odd root or it is a nonsquare residual. -/
theorem counterexample_split {n : ℕ} (hn : 0 < n)
    (hf : ¬ Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n))) :
    IsSquare (truncatedLog n).discr ∧
      ((∃ m : ℕ, OddSquare.Residual m ∧ n = m^2) ∨ NonsquareResidual n) := by
  have h8 : 8 ≤ n := by
    by_contra nh
    exact hf (SmallGalois.symmetric hn (by omega))
  have hD : IsSquare (truncatedLog n).discr := by
    by_contra nh
    exact hf ((symmetric_iff (by omega)).mpr nh)
  refine ⟨hD, ?_⟩
  by_cases hs : IsSquare n
  · obtain ⟨m,hm⟩ := hs
    rw [← pow_two] at hm
    subst n
    rcases Nat.even_or_odd m with he | ho
    · exact (hf (GlobalReduction.symmetric_even_square (by nlinarith) he)).elim
    have hm3 : 3 ≤ m := by nlinarith
    have hm1 := Nat.odd_iff.mp ho
    have hl : 1284239 ≤ m := by
      by_contra nh
      exact hf (OddSquare.symmetric_prefix hm3 (by omega) hm1)
    have hq : OddSquare.ThirdQuarter m := by
      by_contra nh
      exact OddSquare.outside hm3 hm1 nh hD
    exact Or.inl ⟨m, ⟨hl, hm1, hq, fun _ hp => hp.nonsquare hm1 hD⟩, rfl⟩
  exact Or.inr (residual_of_nonsquare_degree (by omega) hs hD)

/-- A failed instance of the fixed target, *outside the residual odd squares*,
forces a nonreal zero strictly to the right of the line for ζ or the Jacobi
character of this very degree's squarefree part. No zero-location assumption,
irreducibility premise or lower bound on the degree is required. -/
theorem counterexample_forces_nonreal {n : ℕ} (hn : 0 < n)
    (hex : ∀ m : ℕ, OddSquare.Residual m → n ≠ m^2)
    (hf : ¬ Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n))) :
    NonsquareResidual n ∧ IsSquare (truncatedLog n).discr ∧
      ∃ (d t : ℕ) (hd : 1 < d) (z : ℂ),
        n = d * t^2 ∧ Squarefree d ∧ d % 4 = 1 ∧ z.im ≠ 0 ∧
        1/2 < z.re ∧ z.re < 1 ∧
        (riemannZeta z = 0 ∨
          @DirichletCharacter.LFunction d ⟨by omega⟩ (jacobiCharacter d hd) z = 0) := by
  obtain ⟨hD,h|hr⟩ := counterexample_split hn hf
  · obtain ⟨m,hm,he⟩ := h
    exact (hex m hm he).elim
  refine ⟨hr,hD,?_⟩
  obtain ⟨d,t,hd,he,hs,h4,hζ|hχ⟩ := residual_obstruction hr
  · obtain ⟨z,hi,hl,hu,hz⟩ := hζ
    refine ⟨d,t,hd,z,he,hs,h4,hi,hl,hu,Or.inl ?_⟩
    rwa [DirichletCharacter.LFunction_modOne_eq] at hz
  · obtain ⟨z,hi,hl,hu,hz⟩ := hχ
    exact ⟨d,t,hd,z,he,hs,h4,hi,hl,hu,Or.inr hz⟩

theorem outside_residual (h : RestrictedZeros)
    {n : ℕ} (hn : 0 < n) (hex : ∀ m : ℕ, OddSquare.Residual m → n ≠ m^2) :
    GlobalReduction.Symmetric n := by
  by_contra hf
  exact no_residual h (counterexample_forces_nonreal hn hex hf).1

/-- The exact degree range in issue #872, with the sole analytic premise explicit. -/
theorem except_odd_squares (h : RestrictedZeros)
    {n : ℕ} (hn : 0 < n) (hex : ∀ m : ℕ, 3 ≤ m → m % 2 = 1 → n ≠ m^2) :
    GlobalReduction.Symmetric n :=
  outside_residual h hn
    (fun m hm => hex m (le_trans (by decide) hm.1) hm.2.1)

end Yamamura.Research.WeilNonreal
end
