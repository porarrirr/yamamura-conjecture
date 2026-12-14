import Yamamura.Research.WeilNonreal

/-! # A quantitative obstruction at non-square degrees (#872)

The analytic test below is defined independently of the Galois target.
For n ≥ 53667 write n = d t² with d > 1 squarefree and d ≡ 1 (mod 4).
Take χ to be the character of modulus one (ε = +1), or the Jacobi
character of d (ε = -1). Let B be CubicTest.spline, the fixed compact
C² cubic in CubicTest.lean, and let u = log n - 1/3. The shifted test is
P(x) = B(x-u) + B(x+u). For each distinct zero s in the open strip,
zeroTerm χ f s is its analytic multiplicity times the real part of
∫ exp((s-1/2)x) f(x) dx over the real line. We test the signed difference

    ε · zeroTerm χ P s - 2 · zeroTerm χ B s.

Only positive differences enter a packet. The proofs zeta_support and
jacobi_support show these cannot come from real or critical-line zeros.
The numerical margin below leaves 3√n/200 after the prime-counting bound;
splitting this allowance equally gives the threshold 3√n/400 per character.
No assumption about simple zeros or summation order is made.

Neither Packet nor SmallPackets uses a discriminant, Galois group,
arithmetic residual predicate or failed instance of the target. The
implication RestrictedZeros → SmallPackets is proved, not the reverse:
SmallPackets only bounds finite positive sums and does not demand absence
of all off-line zeros. Logical strictness is not claimed. SmallPackets
itself and the remaining odd-square problem are open. -/

noncomputable section
namespace Yamamura.Research.WeilPacket

open Real MeasureTheory QuadraticCharacters NonsquareSmoothUpper CubicTest
  EffectiveGrhNonsquare GlobalReduction WeilNormalization WeilNonreal

def defect {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (ε : ℝ) (n : ℕ) (s : Zero χ) : ℝ :=
  ε * zeroTerm χ (pair (shift n)) s - 2 * zeroTerm χ spline s

/-- Distinct zeros in the open strip, with their analytic multiplicities inside
zeroTerm. Only positive contributions off the critical line are included.
The sign ε is +1 for ζ, and -1 for the Jacobi character. -/
def Packet {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ S : Finset (Zero χ),
    (∀ s ∈ S, s.val.im ≠ 0 ∧ s.val.re ≠ 1/2 ∧ 0 < defect χ ε n s) ∧
    (3/400 : ℝ) * √(n : ℝ) < ∑ s ∈ S, defect χ ε n s

def JacobiPacket (d n : ℕ) (hd : 1 < d) : Prop :=
  let _ : NeZero d := ⟨by omega⟩
  Packet (jacobiCharacter d hd) (-1) n

theorem margin (x : ℝ) (hx : 53667 ≤ x) :
    9 + (43/24)*log x + (3/200)*√x < (5/36) * √x := by
  have hx0 : 0 < x := by linarith
  have hs : 231 ≤ √x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have hh := log_le_sub_one_of_pos (show 0 < √x / 256 by positivity)
  rw [log_div (by positivity) (by norm_num), Real.log_sqrt hx0.le,
    show (256 : ℝ) = 2^8 by norm_num, Real.log_pow] at hh
  norm_num at hh
  linarith [Real.log_two_lt_d9]

lemma signed_bound {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) (he : χ.Even) (ε : ℝ) (n : ℕ)
    (hs : ∀ s : Zero χ, 0 < defect χ ε n s → s.val.im ≠ 0 ∧ s.val.re ≠ 1/2)
    (h : ¬ Packet χ ε n) :
    ε * rhs χ (pair (shift n)) - 2 * rhs χ spline ≤ (3/400 : ℝ) * √(n:ℝ) := by
  classical
  have hw := compactWeil436port d χ hp hq he
  have hsum : HasSum (defect χ ε n)
      (ε * rhs χ (pair (shift n)) - 2 * rhs χ spline) :=
    ((hw (pair (shift n)) (pair_C2 _) (pair_compact _) (pair_even _)).mul_left ε).sub
      ((hw spline spline_C2 spline_compact spline_neg).mul_left 2)
  refine le_of_tendsto' hsum ?_
  intro S
  let T := S.filter fun s => 0 < defect χ ε n s
  have hT : ∀ s ∈ T, s.val.im ≠ 0 ∧ s.val.re ≠ 1/2 ∧ 0 < defect χ ε n s := by
    intro s h'
    have hv := (Finset.mem_filter.mp h').2
    exact ⟨(hs s hv).1,(hs s hv).2,hv⟩
  have hle : ∑ s ∈ T, defect χ ε n s ≤ (3/400 : ℝ) * √(n:ℝ) :=
    le_of_not_gt fun e => h ⟨T,hT,e⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ _) ?_) hle
  intro s hs' he'
  exact le_of_not_gt fun e => he' (Finset.mem_filter.mpr ⟨hs',e⟩)

lemma zeta_support (n : ℕ) (s : Zero (1 : DirichletCharacter ℂ 1))
    (h : 0 < defect 1 1 n s) : s.val.im ≠ 0 ∧ s.val.re ≠ 1/2 := by
  constructor
  · intro hi
    have heq : (s.val.re : ℂ) = s.val := by
      apply Complex.ext <;> simp [hi]
    have hz : riemannZeta s.val = 0 :=
      (congrFun (DirichletCharacter.LFunction_modOne_eq (χ := 1)) s.val).symm.trans s.property.2.2
    exact zeta_real_strip s.property.1 s.property.2.1 ((congrArg riemannZeta heq).trans hz)
  intro e
  unfold defect at h
  linarith [(abs_le.mp (critical_term _ (shift n) s e)).2]

lemma jacobi_support {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (n : ℕ) (s : Zero χ)
    (h : 0 < defect χ (-1) n s) : s.val.im ≠ 0 ∧ s.val.re ≠ 1/2 := by
  unfold defect at h
  constructor
  · intro hi
    obtain ⟨hl,hr⟩ := real_terms_favourable χ s hi (shift n)
    linarith
  intro e
  linarith [(abs_le.mp (critical_term _ (shift n) s e)).1]

lemma split_mass {n d t : ℕ} (hr : NonsquareResidual n) (hndt : n = d * t^2)
    (hd4 : d % 4 = 1) : mass d n ≤ log (n : ℝ) := by
  obtain ⟨hn,_,_,_,_,h1,_⟩ := hr
  apply mass_le_log (by omega)
  intro p hp hl hu
  have hgt : n / 2 < p := by omega
  have hp2 : p ≠ 2 := by omega
  have hndvd : ¬ p ∣ n := not_dvd_of_gt_half_lt hp hgt hu
  have hddvd : ¬ p ∣ d := fun h => hndvd (hndt ▸ dvd_mul_of_dvd_left h _)
  have htdvd : ¬ p ∣ t := fun h => hndvd (hndt ▸ dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (n : ZMod p) :=
    (h1 p 1 hp le_rfl (by simpa using hu.le) (by rw [pow_one]; omega)).2 hndvd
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

theorem residual_packet {n : ℕ} (hr : NonsquareResidual n) :
    ∃ (d t : ℕ) (hd : 1 < d), n = d * t^2 ∧ Squarefree d ∧ d % 4 = 1 ∧
      (Packet (1 : DirichletCharacter ℂ 1) 1 n ∨ JacobiPacket d n hd) := by
  obtain ⟨d,t,hndt,hs,hd,h4,hdn⟩ := exists_squarefree_part_mod_four hr.2.1 hr.2.2.2.1
  let _ : NeZero d := ⟨by omega⟩
  refine ⟨d,t,hd,hndt,hs,h4,?_⟩
  by_contra! h
  have hm := split_mass hr hndt h4
  have hn0 := hr.1
  have hn : 2 ≤ n := by omega
  have hcut := margin (n:ℝ) (by exact_mod_cast hn0)
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  have h0 := signed_bound (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one
    (fun x => Or.inr (Or.inl (one_val x))) DirichletCharacter.even_one 1 n (zeta_support n) h.1
  have h1 := signed_bound (jacobiCharacter d hd)
    (jacobiCharacter_isPrimitive hd hs ho) (jacobiCharacter_isQuadratic hd)
    (jacobiCharacter_even hd h4) (-1) n (jacobi_support _ _) h.2
  simp only [rhs, ite_true, Nat.cast_one, log_one, centered_vanish, shift_zero hn,
    spline_zero, show d ≠ 1 by omega, ite_false] at h0 h1
  have hπ : 0 ≤ log π := log_nonneg (by linarith [Real.pi_gt_three])
  have hdn' := log_le_log (show (0:ℝ) < d by exact_mod_cast (show 0 < d by omega))
    (show (d:ℝ) ≤ n by exact_mod_cast hdn)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hshift : (5/36:ℝ) * √(n:ℝ) ≤ 2 * (laplace (pair (shift n)) (1/2)).re :=
    shifted_pole_ge hnR
  linarith only [hm,hcut,h0,h1,hπ,hdn',hshift,archTerm_le,pole_bounds.2,primeSum_upper hd hn]

theorem counterexample_packet {n : ℕ} (hn : 0 < n)
    (hex : ∀ m : ℕ, OddSquare.Residual m → n ≠ m^2)
    (hf : ¬ Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n))) :
    ∃ (d t : ℕ) (hd : 1 < d), n = d * t^2 ∧ Squarefree d ∧ d % 4 = 1 ∧
      (Packet (1 : DirichletCharacter ℂ 1) 1 n ∨ JacobiPacket d n hd) :=
  residual_packet (counterexample_forces_nonreal hn hex hf).1

/-- Uniform finite-sum condition at *all* degrees of this shape, not just
residual degrees. No assertion about the existence of an off-line zero. -/
def SmallPackets : Prop :=
  ∀ (n d t : ℕ) (hd : 1 < d), 53667 ≤ n → n = d * t^2 → Squarefree d → d % 4 = 1 →
    ¬ (Packet (1 : DirichletCharacter ℂ 1) 1 n ∨ JacobiPacket d n hd)

theorem no_packet_of_rightFree {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) (he : χ.Even) (hf : RightFree χ)
    (ε : ℝ) (n : ℕ) : ¬ Packet χ ε n := by
  rintro ⟨S,hS,h⟩
  obtain ⟨s,hs⟩ : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp,Finset.sum_empty] at h
    have hle : 0 ≤ (3/400 : ℝ) * √(n : ℝ) := by positivity
    exact (not_lt_of_ge hle) h
  exact (hS s hs).2.1 (nonreal_on_line χ hp hq he hf s (hS s hs).1)

theorem smallPackets_of_restricted (hf : RestrictedZeros) : SmallPackets := by
  intro n d t hd _ _ hs h4 h
  let _ : NeZero d := ⟨by omega⟩
  rcases h with h|h
  · exact no_packet_of_rightFree _ DirichletCharacter.isPrimitive_one_level_one
      (fun x => Or.inr (Or.inl (one_val x))) DirichletCharacter.even_one hf.1 _ _ h
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  exact no_packet_of_rightFree (jacobiCharacter d hd) (jacobiCharacter_isPrimitive hd hs ho)
    (jacobiCharacter_isQuadratic hd) (jacobiCharacter_even hd h4) (hf.2 d hd hs h4) _ _ h

theorem packet_equivalence (hf : SmallPackets) :
    Yamamura.conjecture ↔
      ∀ m : ℕ, OddSquare.Residual m → ¬ IsSquare (truncatedLog (m^2)).discr := by
  rw [conjecture_iff_residuals]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  intro n hr
  obtain ⟨d,t,hd,he,hs,h4,hp⟩ := residual_packet hr
  exact (hf n d t hd hr.1 he hs h4 hp).elim

end Yamamura.Research.WeilPacket
end
