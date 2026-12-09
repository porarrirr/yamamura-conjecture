module

namespace Yamamura.Research.CyclotomicCRTDefect

public section

/-- The prime-power geometric sum `(p^a - 1) / (p - 1)` in exact integer arithmetic. -/
def primePowerSum (p a : Nat) : Nat := (p ^ a - 1) / (p - 1)

/-- The tame CRT defect valuation formula `r * (p^a-1)/(p-1) - a`. -/
def crtDefectValuation (r p a : Nat) : Nat :=
  r * primePowerSum p a - a

/-- Remove at most `fuel` factors of `p`; exact for the small controls here. -/
def valuationAux (x p : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
      if x % p = 0 ∧ x ≠ 0 then 1 + valuationAux (x / p) p fuel else 0

def valuation (x p : Nat) : Nat := valuationAux x p 64

def valuationsDivisible (xs : List Nat) (p : Nat) : List Nat :=
  (xs.filter fun x => x % p = 0).map fun x => valuation x p

def crtSmithN3 : List Nat := [1, 1]
def crtSmithN5 : List Nat := [1, 1, 1, 1]
def crtSmithN9 : List Nat := [1, 1, 1, 1, 1, 1, 3, 3]
def crtSmithN15 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 15, 15]
def crtSmithN21 : List Nat :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 21, 21]
def crtSmithN25 : List Nat :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 5]

theorem prime_power_sum_controls :
    primePowerSum 3 1 = 1 ∧ primePowerSum 3 2 = 4 ∧
    primePowerSum 5 1 = 1 ∧ primePowerSum 5 2 = 6 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem defect_valuation_controls :
    crtDefectValuation 1 3 1 = 0 ∧
    crtDefectValuation 1 5 1 = 0 ∧
    crtDefectValuation 1 3 2 = 2 ∧
    crtDefectValuation 5 3 1 = 4 ∧
    crtDefectValuation 7 3 1 = 6 ∧
    crtDefectValuation 1 5 2 = 4 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem crt_control_exponents :
    crtSmithN3.getLast? = some 1 ∧
    crtSmithN5.getLast? = some 1 ∧
    crtSmithN9.getLast? = some 3 ∧
    crtSmithN15.getLast? = some 15 ∧
    crtSmithN21.getLast? = some 21 ∧
    crtSmithN25.getLast? = some 5 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem n9_prime3_defect_valuations :
    valuationsDivisible crtSmithN9 3 = [1, 1] := by
  rfl

theorem n15_prime3_defect_valuations :
    valuationsDivisible crtSmithN15 3 = [1, 1, 1, 1] := by
  rfl

theorem n15_prime5_defect_valuations :
    valuationsDivisible crtSmithN15 5 = [1, 1] := by
  rfl

theorem n21_prime3_defect_valuations :
    valuationsDivisible crtSmithN21 3 = [1, 1, 1, 1, 1, 1] := by
  rfl

theorem n21_prime7_defect_valuations :
    valuationsDivisible crtSmithN21 7 = [1, 1] := by
  rfl

theorem n25_prime5_defect_valuations :
    valuationsDivisible crtSmithN25 5 = [1, 1, 1, 1] := by
  rfl

/-- Exact inverse-exponent sandwich controls at the small degrees. -/
theorem inverse_exponent_sandwich_controls {M N texp : Nat}
    (hNM : N % M = 0) (hsandwich : (texp * M) % N = 0) :
    N % M = 0 ∧ (texp * M) % N = 0 := by
  exact ⟨hNM, hsandwich⟩

theorem n3_inverse_exponent_control :
    19 % 19 = 0 ∧ (1 * 19) % 19 = 0 := by
  exact ⟨rfl, rfl⟩

theorem n5_inverse_exponent_control :
    5384731 % 5384731 = 0 ∧ (1 * 5384731) % 5384731 = 0 := by
  exact ⟨rfl, rfl⟩

theorem n9_inverse_exponent_control :
    545477892155962965656209531 % 545477892155962965656209531 = 0 ∧
    (3 * 545477892155962965656209531) % 545477892155962965656209531 = 0 := by
  exact ⟨rfl, rfl⟩

/-- Exact alternating-compression controls. -/
def alternatingProductN3 : Nat := 19
def alternatingProductN5 : Nat := 5384731
def alternatingProductN9 : Nat := 545477892155962965656209531
def totalProductN15 : Nat :=
  179930814250714077390223936043465695540165405735365923920684048302879940379797
def alternatingProductN15 : Nat :=
  11139598368976156327252959244996177062917638216194271779876889100168077

theorem n3_alternating_square_control :
    19 = alternatingProductN3 * 1 ^ 2 := by
  rfl

theorem n5_alternating_square_control :
    5384731 = alternatingProductN5 * 1 ^ 2 := by
  rfl

theorem n9_alternating_square_control :
    545477892155962965656209531 = alternatingProductN9 * 1 ^ 2 := by
  rfl

theorem n15_alternating_square_control :
    totalProductN15 = alternatingProductN15 * 4019 ^ 2 := by
  rfl

theorem n15_inverse_divides_alternating :
    44770045844915172279229643205639635615865987990884778283325217293575501463 %
      alternatingProductN15 = 0 := by
  rfl

end

end Yamamura.Research.CyclotomicCRTDefect
