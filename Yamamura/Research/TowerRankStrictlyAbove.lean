module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith

public section

namespace Yamamura.TowerRankStrictlyAbove

/-- Combine the Cauchy harmonic band budget with the size of an odd
Teichmüller candidate. This bounds the lift index independently of E. -/
theorem order_factor_bounded (Q A b : ℕ)
    (hC : 2*Q+Q^2+1≤2*b) (hb : 2*b<A*Q) : Q+2<A := by
  by_contra! h
  have hmul := Nat.mul_le_mul_right Q h
  rw [add_mul, ← pow_two] at hmul
  omega

/-- After the two Cauchy matrices force the short and long row
counts, this integer bound holds without rounding a square root. -/
theorem cauchy_digit_from_row_counts (Q k s : ℕ) (hQ : 0<Q)
    (hk : 1≤k) (hs : s<Q) (hshort : Q-s≤k-1) (hlong : s≤k) :
    2*Q+Q^2+1≤2*(Q*k+s) := by
  have h₁ : Q+1≤k+s := by omega
  have h₂ : Q+1≤2*k := by omega
  have h₃ := Nat.mul_le_mul_left (Q-1) h₂
  have h₄ := Nat.sub_add_cancel (show 1≤Q by omega)
  nlinarith

/-- Extra output coefficient of a (p=1+t q^j) prime is uniformly
bounded as well, without having to inspect any huge degree. -/
theorem coefficient_bounded (Q C b t : ℕ)
    (hb : Q≤b) (ht : b*t<C*Q) : t<C := by
  by_contra! h
  have hmul := Nat.mul_le_mul hb h
  have hle : C*Q≤b*t := by simpa [Nat.mul_comm] using hmul
  omega

/-- One anchor value gives a proper divisor of every later candidate
in its exponent progression. -/
theorem proper_divisor_from_period (q t e e₀ d : ℕ)
    (hpow : q^e ≡ q^e₀ [MOD d]) (hd : d ∣ 1+t*q^e₀)
    (hlo : 1<d) (hlt : d<1+t*q^e) : ¬(1+t*q^e).Prime := by
  intro hp
  have hc := (Nat.ModEq.refl 1).add ((Nat.ModEq.refl t).mul hpow)
  change (1+t*q^e)%d=(1+t*q^e₀)%d at hc
  rw [Nat.mod_eq_zero_of_dvd hd] at hc
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc) with h|h <;> omega

/-- A known period of the base makes any congruence of exponents
transfer to the prime residue, independently of their size. -/
theorem power_residue_of_exponent_period (a m p e f : ℕ)
    (ha : a^m ≡ 1 [MOD p]) (hef : e ≡ f [MOD m]) :
    a^e ≡ a^f [MOD p] := by
  have reduce (u : ℕ) : a^u ≡ a^(u%m) [MOD p] := by
    have h := (Nat.ModEq.refl (a^(u%m))).mul (ha.pow (u/m))
    simpa only [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] using h
  have he : e%m=f%m := hef
  exact (reduce e).trans ((he ▸ reduce f).symm)

/-- Uniform bounded return gaps once every point of the compact orbit
closure reaches the common open band neighborhood. -/
theorem bounded_recurrent_returns {X : Type*} [TopologicalSpace X]
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U)
    (T : ℕ → X → X) (hT : ∀ k, Continuous (T k))
    (hit : ∀ x ∈ K, ∃ k, T k x ∈ U)
    (O : ℕ → X) (hO : ∀ t, O t ∈ K) (hop : ∀ t k, T k (O t)=O (t+k)) :
    ∃ B : ℕ, ∀ t, ∃ k≤B, O (t+k)∈U := by
  have hC : K ⊆ ⋃ i, (T i) ⁻¹' U := by
    intro x hx
    obtain ⟨k,hk⟩ := hit x hx
    exact Set.mem_iUnion.mpr ⟨k,hk⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover
    (fun i => (T i) ⁻¹' U) (fun i => hU.preimage (hT i)) hC
  refine ⟨F.sup id, fun t => ?_⟩
  have ht : O t∈⋃ i∈F, (T i) ⁻¹' U := hF (hO t)
  obtain ⟨k,hk,hu⟩ : ∃ k∈F, T k (O t)∈U := by
    simpa only [Set.mem_iUnion,Set.mem_preimage,exists_prop] using ht
  exact ⟨k,Finset.le_sup (f:=id) hk,hop t k ▸ hu⟩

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

def pm (b e m : ℕ) := powModFuel b m 64 e

def candidates (J : ℕ) : List (ℕ×ℕ×ℕ) :=
  ((List.range J).flatMap fun j =>
    ((List.range J).flatMap fun i =>
      let Q := 3^i
      let C := 3^j
      let b := Q+(Q^2+1)/2
      ((List.range C).filter fun t => 0<t && t%2==0 && b*t<C*Q).map
        fun t => (j,i,t)))

theorem three_top_candidate_table :
    candidates 3 = [(2,0,2),(2,0,4),(2,1,2)] := by decide

def neg (p x : ℕ) : Bool := pm x ((p-1)/2) p == p-1

def checkRow (E p d mask : ℕ) (fullNeg : Bool) : Bool :=
  let w := fun J => (pm (p-2) (pm 3 (E-J) d) p+p-1)%p
  let ys := [w 0,w 1,w 2,w 3]
  ys.all (fun y => y != 0) &&
  ((List.range 3).all fun j =>
    Bool.xor (neg p (w j)) (neg p (w (j+1))) == mask.testBit j) &&
  (Bool.xor (neg p (w 0)) (neg p (p-3)) == fullNeg)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem explicit_three_rows :
    checkRow 8 2213 2212 1 true = true ∧
    checkRow 8 2237 2236 4 false = true ∧
    checkRow 8 2273 568 7 true = true ∧
    checkRow 29090978288 2213 2212 1 true = true ∧
    checkRow 29090978288 2237 2236 4 false = true ∧
    checkRow 29090978288 2273 568 7 true = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem explicit_period_certificates :
    (29090978288 : ℕ)%663390=8 ∧
    pm 3 663390 1459=1 ∧ pm 3 663390 2917=1 ∧ pm 3 663390 487=1 ∧
    pm 3 663390 2212=1 ∧ pm 3 663390 2236=1 ∧ pm 3 663390 568=1 ∧
    (1+2*3^6 : ℕ)=1459 ∧ (1+4*3^6 : ℕ)=2917 ∧ (1+2*3^5 : ℕ)=487 := by decide

end Yamamura.TowerRankStrictlyAbove
