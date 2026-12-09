# Lean replay of the connection to the actual discriminant

The standalone modules in this PR compile on main's dependency set.
The following companion was built and replayed in a separate checkout
with three not-yet-integrated research sources. It is not a default
import and does not claim a change to the selected route or final target.
The singular-case correction in the companion strategy is a paper
argument, not part of this Lean connection.

| Dependency | Source revision | Git blob |
|---|---|---|
| #106: PAdicBandReduction.lean | e181c43eeee89d9cefc434091d44575d518e43f6 | 6eccea0f241193eee91dc8e907ffbff6c6d29dfc |
| #124: DiscriminantObstructions.lean | a7ee29cfa3b6bdcb0758b0ff7700d795343253bc | 004f8374aa3d16bd959c2d72e75a3dd4b662a004 |
| #202: BandResultantCompression.lean | 528846c1bbd1ff21fc23293dbce721190171aadb | 531f5d5269297903d7335b185c27612a94176405 |

To reproduce, use an expendable checkout of this PR, with Lean and
Mathlib 4.36.0. Fetch each source from its pinned revision, add it at
Yamamura/Research/<basename>, and compare git hash-object to the table.
Save the fenced block below as
Yamamura/Research/PrimePowerInflationIntegration.lean, then run:

~~~sh
lake exe cache get
lake build Yamamura.Research.PrimePowerInflationIntegration
lake env leanchecker --verbose Yamamura.Research.PrimePowerInflationIntegration
~~~

The local composition passed 6,635 Lake jobs and the targeted
leanchecker replay (exit 0). In particular,
discr_not_square_nine_163_tower proves that the rational discriminant
of F_(9*163^(2*k)) is nonsquare for every positive k, rather than
only certifying a finite-field seed residue. The integer square
factor n is removed before reduction modulo p; reducing n times
the resultant first would give zero because p divides n.

~~~lean
module

public import Yamamura.Research.PrimePowerInflation
public import Yamamura.Research.PrimePowerInflationSeedNine
import all Yamamura.Research.PrimePowerInflationSeedNine
public import Yamamura.Research.BandResultantCompression
public import Yamamura.Research.PAdicBandReduction
public import Yamamura.Research.DiscriminantObstructions
import all Yamamura.Research.PAdicBandReduction
import all Yamamura.Research.DiscriminantObstructions
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial
namespace Yamamura.Research.BandResultantCompression

private theorem cleared_shape {p e n : ℕ} [Fact p.Prime] (hp : p.Prime)
    (he : 1 ≤ e) (hlo : p^e ≤ n) (hhi : n < p^(e+1)) :
    ∃ c : ZMod p, c ≠ 0 ∧
      (PAdicBandReduction.clearedTruncatedLog n).map (Int.castRingHom (ZMod p)) =
        (C c * (X * monicBand p (n/p^e)))^(p^e) := by
  let q : ℕ := p^e
  let m : ℕ := n/q
  let u : ZMod p := (PAdicBandReduction.lcmRange n/q : ℕ)
  have hq : 0 < q := pow_pos hp.pos _
  have hm : 0 < m := Nat.div_pos hlo hq
  have hmp : m < p := by
    rw [Nat.div_lt_iff_lt_mul hq]
    simpa only [pow_succ, Nat.mul_comm] using hhi
  have hu : u ≠ 0 := by
    change ((PAdicBandReduction.lcmRange n / p^e : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact PAdicBandReduction.prime_not_dvd_lcmRange_div_pow hp hlo hhi
  have hm0 := nonzero_natCast_of_lt hm hmp
  refine ⟨u/(m : ZMod p), div_ne_zero hu hm0, ?_⟩
  rw [PAdicBandReduction.clearedTruncatedLog_mod_p hp he hlo hhi]
  let H := PAdicBandReduction.harmonicBandPoly p m
  have h1 : C (u/(m : ZMod p)) * (X * monicBand p m) = C u * X * H := by
    change C (u/(m : ZMod p)) * (X * (C (m : ZMod p) * H)) = _
    calc
      _ = (C (u/(m : ZMod p)) * C (m : ZMod p)) * X * H := by ring
      _ = _ := by rw [← C_mul, div_mul_cancel₀ _ hm0]
  change C u * X^q * H.comp (X^q) = (C (u/(m : ZMod p)) * (X * monicBand p m))^q
  rw [h1, band_comp_pow H, mul_pow, mul_pow, ← C_pow, ZMod.pow_card_pow]

private theorem odd_square_mod_four {s : ℕ} (h : Odd s) : s^2 % 4 = 1 := by
  obtain ⟨a,ha⟩ := h
  rw [ha, show (2*a+1)^2 = 4*(a^2+a)+1 by ring]
  omega

private theorem isSquare_product_of_square_degree {s n : ℕ} (hs : s ≠ 0)
    (hdeg : n = s^2) (hmod : n % 4 = 1)
    (h : IsSquare (Yamamura.truncatedLog n).discr) :
    IsSquare (intCriticalProduct n) := by
  obtain ⟨z,hz⟩ := isSquare_int_of_isSquare_discr_mod_four_one hmod h
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(z : ℚ)/(s : ℚ), ?_⟩
  have hz' : (n : ℚ) * (intCriticalProduct n : ℚ) = (z : ℚ)*(z : ℚ) := by
    exact_mod_cast hz
  rw [show (n : ℚ) = (s : ℚ)^2 by exact_mod_cast hdeg] at hz'
  field_simp [show (s : ℚ) ≠ 0 by exact_mod_cast hs]
  nlinarith only [hz']

/-- A negative harmonic seed norm yields a witness at the same prime for
every positive inflation by an even power of that prime. -/
theorem discr_not_square_of_inflated_odd_square_seed {p s : ℕ}
    [Fact p.Prime] (hp : p.Prime) (hodd : Odd p) (hs : Odd s) (hs0 : s ≠ 0)
    (hsp : s^2 < p) (k : ℕ) (hk : k ≠ 0)
    (h1 : (monicBand p (s^2)).eval 1 ≠ 0)
    (hres : ¬ IsSquare ((monicBand p (s^2)).resultant
      (PrimePowerInflation.geom (ZMod p) (s^2)))) :
    ¬ IsSquare (Yamamura.truncatedLog ((s*p^k)^2)).discr := by
  let e := 2*k
  let n := (s*p^k)^2
  let m := s^2
  let H := monicBand p m
  have hq : 0 < p^e := pow_pos hp.pos _
  have hm : 0 < m := pow_pos (Nat.pos_of_ne_zero hs0) _
  have he : 1 ≤ e := by dsimp [e]; omega
  have hmul : n = m * p^e := by
    dsimp [n, m, e]
    rw [mul_pow, Nat.mul_comm 2 k, pow_mul]
  have hdiv : n / p^e = m := by rw [hmul, Nat.mul_div_cancel _ hq]
  have hlo : p^e ≤ n := by rw [hmul]; exact Nat.le_mul_of_pos_left _ hm
  have hhi : n < p^(e+1) := by rw [hmul, pow_succ]; simpa only [Nat.mul_comm p (p^e)] using Nat.mul_lt_mul_of_pos_right hsp hq
  have hn0 : n ≠ 0 := ne_of_gt (hq.trans_le hlo)
  have hn4 : n%4 = 1 := odd_square_mod_four (hs.mul hodd.pow)
  have heven : 2*((n-1)/2) = n-1 := by omega
  obtain ⟨hmon,hd⟩ := monicBand_monic_degree hm hsp
  change H.Monic at hmon
  change H.natDegree = m-1 at hd
  obtain ⟨c,hc,hred⟩ := cleared_shape hp he hlo hhi
  rw [hdiv] at hred
  have hN : (H.natDegree+1)*p^e ≤ n := by rw [hd, Nat.sub_add_cancel hm, hmul]
  have hle : H.natDegree ≤ n-1 := by
    rw [hd]
    exact Nat.sub_le_sub_right (by rw [hmul]; exact Nat.le_mul_of_pos_right _ hq) _
  have hgeom : geom (ZMod p) (n-1) = PrimePowerInflation.geom (ZMod p) n := by
    unfold geom PrimePowerInflation.geom
    rw [Nat.sub_add_cancel (by omega)]
  have hgeomInt : geom ℤ (n-1) = geomSum n := by
    unfold geom geomSum
    rw [Nat.sub_add_cancel (by omega)]
  have hsmall : ¬ IsSquare
      (H.resultant (geom (ZMod p) (n-1) %ₘ H) H.natDegree H.natDegree) := by
    rw [← resultant_modByMonic_small H (geom (ZMod p) (n-1)) hmon (by
      rw [geom_natDegree]
      exact hle),
      hgeom]
    rw [hmul, PrimePowerInflation.zmod_resultant_inflation_stable hodd (ne_of_gt hm) e H h1]
    exact hres
  have hw := nonsquare_of_small_resultant ((n-1)/2) e n 1 H hmon
    (by simpa only [heven] using hle) hN c hc _ hred (by rw [heven]; simpa using hsmall)
  rw [heven, hgeomInt, Nat.cast_one, one_mul] at hw
  change ¬ IsSquare (intCriticalProduct n) at hw
  exact fun hd => hw (isSquare_product_of_square_degree
    (s := s*p^k) (mul_ne_zero hs0 (pow_ne_zero _ hp.ne_zero)) rfl hn4 hd)

private local instance : Fact (Nat.Prime 163) := ⟨by decide⟩

theorem discr_not_square_nine_163_tower (k : ℕ) (hk : k ≠ 0) :
    ¬ IsSquare (Yamamura.truncatedLog ((3*163^k)^2)).discr := by
  apply discr_not_square_of_inflated_odd_square_seed (p := 163) (s := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) k hk
  · change PrimePowerInflation.harmonicNine163.eval 1 ≠ 0
    rw [PrimePowerInflation.harmonicNine163_eval_one]
    decide +kernel
  · change ¬ IsSquare (PrimePowerInflation.harmonicNine163.resultant
      (PrimePowerInflation.geom (ZMod 163) 9))
    simpa only [Nat.pow_zero, Nat.mul_one] using
      PrimePowerInflation.harmonicNine163_inflated_norm_nonsquare 0

end Yamamura.Research.BandResultantCompression
~~~
