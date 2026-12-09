module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum.Prime

public section

namespace Yamamura.PartialInversionJets

/-- Explicit Bézout combination for the two jet coefficients. -/
theorem partialDelta_bezout {A : Type*} [CommRing A]
    (u invu h w : A) (hu : invu*u=1) :
    (2*(u^2-1)-4*h*w) + (w*invu)*(4*h*u) = 2*(u^2-1) := by
  calc
    _ = 2*(u^2-1)-4*h*w + 4*h*w*(invu*u) := by ring
    _ = _ := by rw [hu]; ring

/-- Exact all-depth recovery: the three scalar rows generate the
same ideal as the two partial reciprocal rows whenever their
two depth coefficients have a unit Bézout combination. -/
theorem scalar_span_eq {A : Type*} [CommRing A]
    (r d d1 j1 j2 δ δ1 α β w u0 : A)
    (hd1 : d1 = α*r+β*d)
    (hj1 : j1 = δ*d)
    (hj2 : j2 = δ1*d+δ*d1)
    (hBez : δ+w*δ1=u0) (hunit : IsUnit u0) :
    Ideal.span ({r,j1,j2} : Set A) = Ideal.span ({r,d} : Set A) := by
  let I : Ideal A := Ideal.span ({r,j1,j2} : Set A)
  let J : Ideal A := Ideal.span ({r,d} : Set A)
  have hrI : r ∈ I := Ideal.subset_span (by simp)
  have h1I : j1 ∈ I := Ideal.subset_span (by simp)
  have h2I : j2 ∈ I := Ideal.subset_span (by simp)
  have hrJ : r ∈ J := Ideal.subset_span (by simp)
  have hdJ : d ∈ J := Ideal.subset_span (by simp)
  have hδdI : δ*d ∈ I := hj1 ▸ h1I
  have hδd1I : δ*d1 ∈ I := by
    rw [hd1]
    have heq : δ*(α*r+β*d) = (δ*α)*r+β*(δ*d) := by ring
    rw [heq]
    exact I.add_mem (I.mul_mem_left _ hrI) (I.mul_mem_left _ hδdI)
  have hδ1dI : δ1*d ∈ I := by
    have hz := I.sub_mem h2I hδd1I
    rwa [hj2, add_sub_cancel_right] at hz
  have h0dI : u0*d ∈ I := by
    rw [← hBez, add_mul, mul_assoc]
    exact I.add_mem hδdI (I.mul_mem_left _ hδ1dI)
  have hdI : d ∈ I := by
    obtain ⟨u,rfl⟩ := hunit
    simpa [← mul_assoc] using I.mul_mem_left (↑u⁻¹) h0dI
  have hd1J : d1 ∈ J := by
    rw [hd1]
    exact J.add_mem (J.mul_mem_left _ hrJ) (J.mul_mem_left _ hdJ)
  have h1J : j1 ∈ J := hj1 ▸ J.mul_mem_left δ hdJ
  have h2J : j2 ∈ J := hj2 ▸ J.add_mem (J.mul_mem_left _ hdJ) (J.mul_mem_left _ hd1J)
  change I=J
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hrJ
    · exact h1J
    · exact h2J
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hrI
    · exact hdI

/-- The two forcing terms of the partial reciprocal system cancel
in the differentiated scalar combination. -/
theorem cancel_jet_forcing {A : Type*} [CommRing A]
    (u y h p p1 d d1 f : A)
    (hp : p1 = h*d + (u-1)*f)
    (hd : (y-2)*((y+2)*d1) = h*p-y*d+(u+1)*(y-2)*f) :
    (y-2)*((u+1)*p1-(u-1)*(d+(y+2)*d1)) =
      (h*(u+1)*(y-2)+2*(u-1))*d-h*(u-1)*p := by
  calc
    _ = (y-2)*((u+1)*p1-(u-1)*d)-(u-1)*((y-2)*((y+2)*d1)) := by ring
    _ = _ := by rw [hp,hd]; ring

/-- The norm derivative follows from the two partial equations,
with the orientation sign retained. -/
theorem stationary_norm_jet {A : Type*} [CommRing A]
    (w p p1 d d1 y u h l q : A)
    (hp : w*(p1-h*d) = l*u*(u-1)*q)
    (hd : w*(y*d+(y^2-4)*d1-h*p) = l*u*(u+1)*(y-2)*q) :
    w*(2*p*p1-2*y*d^2-2*(y^2-4)*d*d1) =
      2*l*u*q*((u-1)*p-(u+1)*(y-2)*d) := by
  calc
    _ = 2*p*(w*(p1-h*d))-2*d*(w*(y*d+(y^2-4)*d1-h*p)) := by ring
    _ = _ := by rw [hp,hd]; ring

theorem exact_partial_pair_constants :
    Nat.powMod 212 79 317 = 1 ∧
    (2*(212^2-1)-4*119*(212^2+1+212) : ℤ) % 317 = 262 ∧
    Nat.powMod 26 158 317 = 1 ∧ Nat.powMod 70 158 317 = 1 ∧
    Nat.powMod 237 158 317 = 316 := by decide

theorem exceptional_integer_constants :
    Nat.powMod 7 3 19 = 1 ∧
    (2*(7^2-1)-4*8*(7^2+1-7*4) : ℤ) % 19 = 0 := by decide

def silentSeed : ℕ := 3^6 * 7^4

theorem silentSeedData :
    6*2^20 < 4*silentSeed ∧ 4*silentSeed < 7*2^20 ∧
    2*883^2 < silentSeed ∧ silentSeed < 3*883^2 ∧
    silentSeed / 883 = 2*883+216 ∧
    Nat.powMod (738*599) 441 883 = 882 := by decide

def silent883Term (k : ℕ) : ℕ :=
  let z := Nat.powMod 244589 k 779689
  if k % 883 = 0 then z * Nat.powMod (k / 883) 778805 779689 % 779689
  else 883 * z * Nat.powMod k 778805 779689 % 779689

def silent883Value : ℕ :=
  (List.range (2*883+216)).foldl
    (fun a k => (a+silent883Term (k+1)) % 779689) 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Exact independent sparse mod-883² value for the real-silent
family; this numerical declaration is not the local norm bridge. -/
theorem silent883_stationary_digit :
    silent883Value = 660484 ∧ 660484 = 883*748 := by decide

/-- Actual partial-inert controls with the same negative probe
but opposite rational unit symbols. -/
theorem partial36847_symbols :
    Nat.powMod 4887 18423 36847 = 1 ∧
    Nat.powMod 25980 18423 36847 = 36846 ∧
    Nat.powMod 10645 18423 36847 = 36846 ∧
    Nat.powMod (4887*25980) 18423 36847 = 36846 ∧
    Nat.powMod 12561 18423 36847 = 1 ∧
    Nat.powMod 6977 18423 36847 = 1 ∧
    Nat.powMod 22070 18423 36847 = 1 ∧
    Nat.powMod 8181 18423 36847 = 36846 ∧
    (12561*6977 : ℕ) % 36847 = 15931 ∧
    (22070*8181 : ℕ) % 36847 = 4370 := by decide

def table883 (a c : ℕ) : ℕ × List ℕ × ℕ :=
  (List.range 882).foldl (fun st j =>
    let i := j+1
    let t := (st.1+c*Nat.powMod 881 i 883*Nat.powMod i 881 883)%883
    (t, if t == 0 then i::st.2.1 else st.2.1, if i == 489 then t else st.2.2)
  ) (a, [], 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem window883_zero_rows :
    (table883 597 4).2.1 = [636] ∧ (table883 85 613).2.1 = [505,182] ∧
    (table883 85 613).2.2 = 483 ∧ Nat.powMod 483 441 883 = 882 :=
  by decide

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 10000 in
theorem escape_probe_arithmetic :
    843823^50 < 3^260*7^204 ∧
    3^260*7^204 < 2*843823^50 ∧
    Nat.powMod 16850 18423 36847 = 36846 ∧
    Nat.powMod 27400 18423 36847 = 36846 := by decide

end Yamamura.PartialInversionJets
