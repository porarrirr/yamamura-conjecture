# Third-band quadratic norm and prime-43 square tower

Primary role: formalization for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), node `target` (exploration). This independently reviewable module proves the recurrence proposed in #72 and connects it to the prime-power bands of #106, complementary to #124 (bands one and two). The short-offset formulas of #93 are a different optimization close to `n/3`. No fixed target, proof graph, or active route changed.

Let `G_n = 1 + X + ... + X^(n−1)`, `Q = 2X²+3X+6`, and `U_0=2, U_1=−3, U_(j+2)=−3U_(j+1)−12U_j`. For every `n ≥ 1`:

```text
11 Res(G_n,Q) = 2^n + 6^n − U_n.
```

The identity uses no division by eleven, and holds in every field of characteristic not two and also over the integers. If `a,b` are the two roots of `Q` counted with multiplicity, then `2(a+b)=−3`, `ab=3`, `2(a−1)(b−1)=11`, and `U_n=(2a)^n+(2b)^n`. Use `(x−1)G_n(x)=x^n−1`. At eleven the exact split roots are 1 and 3. At thirteen the repeated root 9 gives a square quadratic norm for every odd `n`, including zero if it vanishes. The integral auxiliary resultant itself is `5 mod 8` for **every** `n ≥ 3`, even or odd. That last assertion is not about the original discriminant.

For a prime `p ≥ 5`, `q=p^e`, `e ≥ 1`, and `3q ≤ n < 4q`, the cleared polynomial reduces to `(cXQ)^q` for nonzero `c` in the field with `p` elements. The standalone `resultant_mod_prime` takes exactly this coefficient identity, handles the declared Sylvester dimensions, and gives `R mod p = (−c)^(n−1) Res(G_n,Q)`. In the composition below #106 supplies the coefficient identity, and #124 supplies the exact discriminant bridge: when `n=1 mod 4`, a nonresidue `n Res(G_n,Q)` modulo `p` proves that `disc(F_n)` is not a rational square. For `p ≠ 11` one may equivalently divide the Lucas formula by eleven.

## Explicit results and limit

- **An infinite square tower:** let `k ≥ 1`, `s=79·43^k+42`, `n=s²`. Then `3·43^(2k+2) ≤ n < 4·43^(2k+2)` and `n=1 mod 4, n=25 mod 42, n=1 mod 43`. At `p=43` the roots are 31 and 32. At `n=25 mod 42` the resultant is `30 mod 43`, a quadratic nonresidue. The composition verifies `discr_not_square_43_tower` and certificates for `6241=79², 6561=81²` (the two latter degrees use `p=43,e=2`). The tower proof holds for all `k`, not just the integers tested in a search.
- **A limit of band three alone:** at degree 81 the only admissible pairs `(p,e)`, `p ≥ 5`, are `(5,2)` and `(23,1)`. Their quadratic norms are respectively 1 and `12=9² mod 23`, both nonzero. The theorem `norm_81_no_third_band_witness` exhausts all admissible prime powers. This is not a conjecture counterexample: #124 proves the same degree has a nonsquare discriminant using band two at 37.
- **Remaining obstruction:** selecting a nonresidue or an odd valuation for every prescribed square degree. Neither the auxiliary mod-eight obstruction nor this explicit tower yields pointwise selection in general. Degree 81 shows that one cannot prove this using only third-band unit characters.

## Reproduction

Lean and Mathlib 4.36.0. Standalone: `lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`. The eight tests and the 4,208-job build and per-module kernel replay pass. No new axioms, proof graph, active route, or target modifications.

### Checked temporary composition with #106 and #124

The following is intentionally kept out of the standalone import graph while the dependencies are being reviewed. In a temporary checkout add exactly these files (the paths below are relative to the repository root):

| PR head | File under `Yamamura/Research/` | Git blob |
| --- | --- | --- |
| #106 `e181c43eeee89d9cefc434091d44575d518e43f6` | `PAdicBandReduction.lean` | `6eccea0f241193eee91dc8e907ffbff6c6d29dfc` |
| #124 `a7ee29cfa3b6bdcb0758b0ff7700d795343253bc` | `DiscriminantObstructions.lean` | `004f8374aa3d16bd959c2d72e75a3dd4b662a004` |

Save the following as `Yamamura/Research/ThirdBandIntegration.lean` in that **temporary** checkout. The 6,632-job build and independent kernel replay check the actual `truncatedLog` discriminant statements.

```lean
module
public import Yamamura.Research.ThirdBandLucas
public import Yamamura.Research.PAdicBandReduction
public import Yamamura.Research.DiscriminantObstructions
import all Yamamura.Research.DiscriminantObstructions
import all Yamamura.Research.PAdicBandReduction
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.ThirdBandLucas

open Polynomial
open scoped BigOperators

private theorem reduced_shape {p e n : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hp5 : 5 ≤ p) (he : 1 ≤ e) (hl : 3*p^e ≤ n) (hh : n < 4*p^e) :
    ∃ c : ZMod p, c ≠ 0 ∧
      (PAdicBandReduction.clearedTruncatedLog n).map (Int.castRingHom (ZMod p)) =
        (C c * (X * quad (ZMod p))) ^ (p^e) := by
  let K := ZMod p
  let q := p^e
  let u : K := (PAdicBandReduction.lcmRange n / q : ℕ)
  have h₂ : (2 : K) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have h₃ : (3 : K) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have h₆ : (6 : K) ≠ 0 := by
    convert mul_ne_zero h₂ h₃ using 1; norm_num
  have hqlo : p^e ≤ n := by omega
  have hqhi : n < p^(e+1) := by
    rw [pow_succ]
    exact hh.trans_le (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right q (show 4 ≤ p by omega))
  have hu : u ≠ 0 := by
    rw [show u = ((PAdicBandReduction.lcmRange n / q : ℕ) : K) by rfl,
      ne_eq, ZMod.natCast_eq_zero_iff]
    exact PAdicBandReduction.prime_not_dvd_lcmRange_div_pow hp hqlo hqhi
  refine ⟨u/6, div_ne_zero hu h₆, ?_⟩
  have hm : n / p^e = 3 := Nat.div_eq_of_lt_le hl hh
  rw [PAdicBandReduction.clearedTruncatedLog_mod_p hp he hqlo hqhi, hm]
  change C u * X^q * (PAdicBandReduction.harmonicBandPoly p 3).comp (X^q) = _
  unfold PAdicBandReduction.harmonicBandPoly
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, inv_one, pow_zero,
    C_1, mul_one, pow_one, add_comp, one_comp, mul_comp, C_comp, pow_comp, X_comp]
  have hbase : C (u/6) * (X * quad K) =
      C u * (X * (1 + C ((2 : K)⁻¹)*X + C ((3 : K)⁻¹)*X^2)) := by
    have hpoly : (C (6 : K) * (1 + C ((2 : K)⁻¹)*X + C ((3 : K)⁻¹)*X^2) : K[X]) =
          quad K := by
      have h32 : (C 6 * C ((2 : K)⁻¹) : K[X]) = C 3 := by
        rw [← C_mul]; congr 1
        field_simp; norm_num
      have h23 : (C 6 * C ((3 : K)⁻¹) : K[X]) = C 2 := by
        rw [← C_mul]; congr 1
        field_simp; norm_num
      unfold quad
      linear_combination X*h32 + X^2 * h23
    let H : K[X] := 1 + C ((2 : K)⁻¹)*X + C ((3 : K)⁻¹)*X^2
    change C (u/6) * (X * quad K) = C u * (X * H)
    rw [← hpoly]
    change C (u/6) * (X * (C 6 * H)) = _
    calc
      _ = (C (u/6) * C 6) * (X * H) := by ring
      _ = _ := by rw [← C_mul, div_mul_cancel₀ _ h₆]
  rw [hbase]
  have hpow (z : K) : (C z : K[X])^q = C z := by
    rw [← C_pow, ZMod.pow_card_pow]
  rw [mul_pow, mul_pow, hpow, add_pow_char_pow, add_pow_char_pow, one_pow,
    mul_pow, mul_pow, hpow, hpow]
  change C u * X^q * (1 + C ((2 : K)⁻¹) * X^q + C ((3 : K)⁻¹) * (X^q)^2) =
    C u * (X^q * (1 + C ((2 : K)⁻¹) * X^q + C ((3 : K)⁻¹) * (X^2)^q))
  have heq : (X^q : K[X])^2 = (X^2)^q := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm q 2]
  rw [heq, mul_assoc]

/-- Third-band character criterion composed with the exact integral discriminant bridge. -/
theorem discr_not_square_of_quad {p e n : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hp5 : 5 ≤ p) (he : 1 ≤ e) (hl : 3*p^e ≤ n) (hh : n < 4*p^e)
    (hn : n % 4 = 1)
    (hw : ¬ IsSquare ((n : ZMod p) *
      (geom (ZMod p) (n-1)).resultant (quad (ZMod p)) (n-1) 2)) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  obtain ⟨c,hc,hred⟩ := reduced_shape hp hp5 he hl hh
  have h₂ : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have h := resultant_mod_prime h₂ (n-1) e n hl c hc _ hred
  have hg : geom ℤ (n-1) = geomSum n := by
    unfold geom geomSum
    rw [Nat.sub_add_cancel (by omega)]
  have hr : (geom ℤ (n-1)).resultant (PAdicBandReduction.clearedTruncatedLog n) (n-1) n =
      intCriticalProduct n := by
    rw [hg, resultant_comm]
    have hs : (-1 : ℤ)^((n-1)*n) = 1 := by
      exact (show Even ((n-1)*n) from (show Even (n-1) by exact ⟨(n-1)/2, by omega⟩).mul_right n).neg_one_pow
    rw [hs, one_mul]
    rfl
  rw [hr] at h
  intro hsq
  obtain ⟨k, hk⟩ := isSquare_int_of_isSquare_discr_mod_four_one hn hsq
  have hm := congrArg (Int.castRingHom (ZMod p)) hk
  change (((n : ℤ) * intCriticalProduct n : ℤ) : ZMod p) = ((k*k : ℤ) : ZMod p) at hm
  push_cast at hm
  have hn2 : n-1 = 2*((n-1)/2) := by omega
  let v := (-c)^((n-1)/2)
  have hv : v ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hc)
  have hp2 : (-c)^(n-1) = v^2 := by rw [hn2, mul_comm 2, pow_mul]
  rw [h, hp2] at hm
  apply hw
  refine ⟨(k : ZMod p)/v, ?_⟩
  field_simp [hv]
  linear_combination hm

/-- The Lucas expression gives the same discriminant criterion away from 11. -/
theorem discr_not_square_of_lucas {p e n : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hp5 : 5 ≤ p) (he : 1 ≤ e) (hl : 3*p^e ≤ n) (hh : n < 4*p^e)
    (hn : n % 4 = 1) (h₁₁ : (11 : ZMod p) ≠ 0)
    (hw : ¬ IsSquare ((n : ZMod p) * ((2^n + 6^n - lucas (ZMod p) n) / 11))) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  apply discr_not_square_of_quad hp hp5 he hl hh hn
  have h₂ : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have h := norm_identity h₂ (n-1)
  rw [Nat.sub_add_cancel (by omega)] at h
  have hnorm : (geom (ZMod p) (n-1)).resultant (quad (ZMod p)) (n-1) 2 =
      ((2^n + 6^n - lucas (ZMod p) n) / 11) :=
    (eq_div_iff h₁₁).mpr (by rwa [mul_comm])
  rwa [hnorm]

private local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

theorem discr_not_square_6241 : ¬ IsSquare (Yamamura.truncatedLog 6241).discr := by
  apply discr_not_square_of_quad (p:=43) (e:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  change ¬ IsSquare ((6241 : ZMod 43) * (geom (ZMod 43) 6240).resultant (quad (ZMod 43)) 6240 2)
  rw [norm_6241_zmod43]
  decide

theorem discr_not_square_6561 : ¬ IsSquare (Yamamura.truncatedLog 6561).discr := by
  apply discr_not_square_of_quad (p:=43) (e:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  change ¬ IsSquare ((6561 : ZMod 43) * (geom (ZMod 43) 6560).resultant (quad (ZMod 43)) 6560 2)
  rw [norm_6561_zmod43]
  decide

/-- An infinite explicit shifted square tower certified at one fixed prime. -/
theorem discr_not_square_43_tower (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSquare (Yamamura.truncatedLog ((79*43^k+42)^2)).discr := by
  let q : ℕ := 43^k
  let s : ℕ := 79*q+42
  let n : ℕ := s^2
  have hq : 43 ≤ q := by
    change 43 ≤ 43^k
    simpa using Nat.pow_le_pow_right (by decide : 0 < 43) hk
  have hpows : 43^(2*k+2) = 1849*q^2 := by
    rw [pow_add, mul_comm 2 k, pow_mul]
    change q^2 * 1849 = 1849*q^2
    ring
  have hlo : 3*43^(2*k+2) ≤ n := by
    rw [hpows]
    unfold n s
    nlinarith [Nat.zero_le q]
  have hhi : n < 4*43^(2*k+2) := by
    rw [hpows]
    have hs : s ≤ 80*q := by dsimp [s]; omega
    have hh : n ≤ (80*q)^2 := Nat.pow_le_pow_left hs 2
    have hq0 : 0 < q^2 := pow_pos (by omega) 2
    nlinarith
  have hq42 : q ≡ 1 [MOD 42] := by
    simpa only [one_pow] using (show 43 ≡ 1 [MOD 42] by decide).pow k
  have hs42 : s ≡ 79 [MOD 42] := by
    change 79*q+42 ≡ 79 [MOD 42]
    exact ((hq42.mul_left 79).add_right 42).trans (by decide)
  have hn42 : n ≡ 25 [MOD 42] := (hs42.pow 2).trans (by decide)
  have hn4 : n % 4 = 1 := by
    have hs2 : s ≡ 1 [MOD 2] := (hs42.of_dvd (by decide : 2 ∣ 42)).trans (by decide)
    change s % 2 = 1 at hs2
    change s^2 % 4 = 1
    obtain ⟨b,hb⟩ : ∃ b, s = 2*b+1 := ⟨s/2, by omega⟩
    rw [hb, show (2*b+1)^2 = 4*(b^2+b)+1 by ring]
    omega
  change ¬ IsSquare (Yamamura.truncatedLog n).discr
  apply discr_not_square_of_quad (p:=43) (e:=2*k+2) (by decide) (by decide) (by omega) hlo hhi hn4
  change n % 42 = 25 at hn42
  have hn1 : n-1 = 42*(n/42)+24 := by omega
  rw [show (geom (ZMod 43) (n-1)).resultant (quad (ZMod 43)) (n-1) 2 = 30 by
    rw [hn1, norm_mod43_progression]]
  have hq0 : (q : ZMod 43) = 0 := by
    change ((43^k : ℕ) : ZMod 43) = 0
    push_cast
    rw [show (43 : ZMod 43) = 0 by decide, zero_pow (by omega)]
  have hn43 : (n : ZMod 43) = 1 := by
    simp only [n, s, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hq0]
    decide
  rw [hn43]
  decide

end Yamamura.Research.ThirdBandLucas
```

### Checked Galois endpoint for the entire tower

For an end-to-end replay, add the following additional pinned files under `Yamamura/Research/` in the same temporary checkout:

| PR head | File | Git blob |
| --- | --- | --- |
| #117 `e5a1731966538a1850e8a373952104946b1224af` | `DiscriminantGaloisBridge.lean` | `f14cd97c58f4fe51f23752f08271e06217312967` |
| #132 `f052c6636c8086126981e89080c6bbb47b9a94ee` | `JordanPrimeInterval.lean` | `38d6e7ba21368be4ab7b44faae498e1a5484bfa5` |
| #132 `f052c6636c8086126981e89080c6bbb47b9a94ee` | `JordanPrimeCycle.lean` | `ee0e59f5ba9b343f3682be45e200343cefa2e1e2` |
| #143 `4e75dae8d30a3fc0026882dd989221b5ca18fc45` | `LongPrimeLocalDegree.lean` | `cf9143d2457e6fccc368c911c64f4226a6dcb566` |

The following as `ThirdBandTowerEndpoint.lean` connects the preceding discriminant proof to the existing verified alternating containment and proves `Gal(F_n) ≃ S_n` for every degree in the prime-43 tower. This is a family theorem, not `Yamamura.conjecture`. Its axiom receipt is `propext`, `Classical.choice`, `Quot.sound`.

```lean
import Yamamura.Research.ThirdBandIntegration
import Yamamura.Research.LongPrimeLocalDegree
import Yamamura.Research.JordanPrimeCycle
import Yamamura.Research.DiscriminantGaloisBridge

open Polynomial Yamamura Yamamura.Research

theorem truncation_irreducible_large {n : ℕ} (hn : 12 ≤ n) : Irreducible (truncatedLog n) := by
  obtain ⟨p, q, hp, hq, hpq, hp1, hp2, hq1, hq2⟩ := JordanPrimeInterval.exists_two_primes_mid n hn
  exact LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes n p q hp hq hpq hp1 hp2 hq1 hq2

theorem truncation_alternating_large {n : ℕ} (hn : 12 ≤ n) :
    DiscriminantGaloisBridge.alternatingRoots (truncatedLog n) ≤
      (DiscriminantGaloisBridge.rootAction (truncatedLog n)).range := by
  classical
  have hn0 : 0 < n := by omega
  have hd := LongPrimeLocalDegree.truncation_natDegree hn0
  refine JordanPrimeCycle.gal_alternating_le_of_irreducible_of_long_prime_window
    (truncatedLog n) (truncation_irreducible_large hn) (hd.symm ▸ (by omega : 8 ≤ n)) ?_
  intro p hp hb hf
  let : Fact p.Prime := ⟨hp⟩
  have hb' : n < 2 * p := hd ▸ hb
  have hf' : p + 3 ≤ n := hd ▸ hf
  obtain ⟨x, _, hdegree⟩ := LongPrimeLocalDegree.exists_long_band_local_degree p n (by omega) hb'
  exact JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree (truncatedLog n)
    (truncation_irreducible_large hn) x hdegree

theorem yamamura_large_of_nonsquare {n : ℕ} (hn : 12 ≤ n)
    (hD : ¬ IsSquare (truncatedLog n).discr) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) :=
  DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare
    (by omega) hD (truncation_alternating_large hn)

#print axioms yamamura_large_of_nonsquare
#print axioms truncation_alternating_large

theorem yamamura_43_tower (k : ℕ) (hk : 1 ≤ k) :
    Nonempty ((truncatedLog ((79*43^k+42)^2)).Gal ≃*
      Equiv.Perm (Fin ((79*43^k+42)^2))) := by
  have hs : 42 ≤ 79*43^k+42 := by omega
  exact yamamura_large_of_nonsquare
    (le_trans (by decide : 12 ≤ 42^2) (Nat.pow_le_pow_left hs 2))
    (ThirdBandLucas.discr_not_square_43_tower k hk)

#print axioms yamamura_43_tower
```
