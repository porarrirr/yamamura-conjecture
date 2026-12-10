import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace Yamamura.Research.PrimeSectorAliasing

/-- A fixed invertible scalar residue can be realized by a squarefree
two-prime product in which the first prime has any independently chosen
invertible residue. Both primes may exceed any prescribed cutoff. -/
theorem prime_pair {m : ℕ} [NeZero m] (a b : (ZMod m)ˣ) (B : ℕ) :
    ∃ p q : ℕ, B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      (p : ZMod m) = (b : ZMod m) ∧ (q : ZMod m) = ↑(b⁻¹*a) ∧
      (p*q : ZMod m) = (a : ZMod m) := by
  obtain ⟨p,hpB,hp,hpb⟩ := Nat.forall_exists_prime_gt_and_eq_mod b.isUnit B
  obtain ⟨q,hqp,hq,hqa⟩ := Nat.forall_exists_prime_gt_and_eq_mod (b⁻¹*a).isUnit p
  refine ⟨p,q,hpB,hqp,hp,hq,hpb,hqa,?_⟩
  rw [hpb,hqa,← Units.val_mul, mul_inv_cancel_left]

/-- Vary the first CRT coordinate of the first prime while the second
coordinate is entirely contributed by that prime. The second prime
compensates without changing the latter coordinate. -/
theorem choose_sector {d e : ℕ} [NeZero (d*e)] (hd : d.Coprime e)
    (a : (ZMod (d*e))ˣ) (r : (ZMod d)ˣ) (B : ℕ) :
    ∃ p q : ℕ, B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      (p*q : ZMod (d*e)) = (a : ZMod (d*e)) ∧
      ZMod.chineseRemainder hd (p : ZMod (d*e)) =
        ((r : ZMod d), (ZMod.chineseRemainder hd (a : ZMod (d*e))).2) ∧
      (ZMod.chineseRemainder hd (q : ZMod (d*e))).2 = 1 := by
  let crt := ZMod.chineseRemainder hd
  let castE : ZMod (d*e) →+* ZMod e := (RingHom.snd (ZMod d) (ZMod e)).comp crt.toRingHom
  let ua := Units.map castE.toMonoidHom a
  let u : (ZMod d × ZMod e)ˣ :=
    { val := ((r : ZMod d), (ua : ZMod e))
      inv := ((↑(r⁻¹) : ZMod d), (↑(ua⁻¹) : ZMod e))
      val_inv := by ext <;> simp
      inv_val := by ext <;> simp }
  let b := Units.map crt.symm.toMonoidHom u
  have hb : crt (b : ZMod (d*e)) = ((r : ZMod d), (crt (a : ZMod (d*e))).2) := by
    change crt (crt.symm _) = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  obtain ⟨p,q,hpB,hpq,hp,hq,hpb,hqb,hprod⟩ := prime_pair a b B
  have hmap : Units.map castE.toMonoidHom b = Units.map castE.toMonoidHom a := by
    apply Units.ext
    change (crt (b : ZMod (d*e))).2 = (crt (a : ZMod (d*e))).2
    rw [hb]
  have hqmap : Units.map castE.toMonoidHom (b⁻¹*a) = 1 := by
    rw [map_mul,map_inv,hmap,inv_mul_cancel]
  refine ⟨p,q,hpB,hpq,hp,hq,hprod, by simpa only [hpb] using hb, ?_⟩
  rw [hqb]
  exact congrArg (fun x : (ZMod e)ˣ => (x : ZMod e)) hqmap


/-- Two squarefree products have the same scalar observation, with identical
7-characters on corresponding prime factors but different first-prime sectors. -/
theorem opposite_243_sectors {v e : ℕ} [NeZero (3^v*e)]
    (hv : 0 < v) (h243 : 243 ∣ 3^v) (he : (3^v).Coprime e) (h7 : 7 ∣ e)
    (a : (ZMod (3^v*e))ˣ) (B : ℕ) :
    ∃ p₀ q₀ p₁ q₁ : ℕ,
      B < p₀ ∧ p₀ < q₀ ∧ q₀ < p₁ ∧ p₁ < q₁ ∧
      p₀.Prime ∧ q₀.Prime ∧ p₁.Prime ∧ q₁.Prime ∧
      (p₀*q₀ : ZMod (3^v*e)) = (a : ZMod (3^v*e)) ∧
      (p₁*q₁ : ZMod (3^v*e)) = (a : ZMod (3^v*e)) ∧
      (p₀ : ZMod 243) = 1 ∧ (p₁ : ZMod 243) = 4 ∧
      (p₀ : ZMod 7) = ZMod.castHom h7 (ZMod 7)
        (ZMod.chineseRemainder he (a : ZMod (3^v*e))).2 ∧
      (p₁ : ZMod 7) = (p₀ : ZMod 7) ∧
      (q₀ : ZMod 7) = 1 ∧ (q₁ : ZMod 7) = 1 := by
  have h4 : IsUnit (4 : ZMod (3^v)) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 3) hv).mpr
      (by decide : ¬ 3 ∣ 4)
  obtain ⟨p₀,q₀,hB,hpq₀,hp₀,hq₀,hm₀,hpcrt₀,hqcrt₀⟩ := choose_sector he a 1 B
  obtain ⟨p₁,q₁,hB₁,hpq₁,hp₁,hq₁,hm₁,hpcrt₁,hqcrt₁⟩ :=
    choose_sector he a h4.unit q₀
  refine ⟨p₀,q₀,p₁,q₁,hB,hpq₀,hB₁,hpq₁,hp₀,hq₀,hp₁,hq₁,hm₀,hm₁,?_,?_,?_,?_,?_,?_⟩
  · have h := congrArg (fun t : ZMod (3^v) × ZMod e =>
        ZMod.castHom h243 (ZMod 243) t.1) hpcrt₀
    simpa [ZMod.cast_one (R := ZMod 243) h243] using h
  · have h := congrArg (fun t : ZMod (3^v) × ZMod e =>
        ZMod.castHom h243 (ZMod 243) t.1) hpcrt₁
    have hcast : (ZMod.cast (4 : ZMod (3^v)) : ZMod 243) = 4 :=
      ZMod.cast_natCast (R := ZMod 243) h243 (4 : ℕ)
    rw [← hcast]
    simpa using h
  · have h := congrArg (fun t : ZMod (3^v) × ZMod e =>
        ZMod.castHom h7 (ZMod 7) t.2) hpcrt₀
    simpa using h
  · have h0 := congrArg (fun t : ZMod (3^v) × ZMod e =>
        ZMod.castHom h7 (ZMod 7) t.2) hpcrt₀
    have h1 := congrArg (fun t : ZMod (3^v) × ZMod e =>
        ZMod.castHom h7 (ZMod 7) t.2) hpcrt₁
    simpa using h1.trans h0.symm
  · simpa [ZMod.cast_one (R := ZMod 7) h7] using congrArg (ZMod.castHom h7 (ZMod 7)) hqcrt₀
  · simpa [ZMod.cast_one (R := ZMod 7) h7] using congrArg (ZMod.castHom h7 (ZMod 7)) hqcrt₁

end Yamamura.Research.PrimeSectorAliasing
