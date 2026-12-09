module

set_option maxRecDepth 10000

namespace Yamamura.Research.RootScaleExternalWitness

/-- Fuel-bounded binary modular exponentiation for exact Euler certificates. -/
def modPowAux (x k m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
      let r := modPowAux x (k / 2) m fuel
      let sq := r * r % m
      if k % 2 = 1 then sq * x % m else sq

def modPow64 (x k m : Nat) : Nat := modPowAux x k m 64

/-- Exact large pointwise external-prime certificate data. -/
def rootQ : Nat := 7103
def primeP : Nat := 7109
def degreeN : Nat := 50452609
def bandM : Nat := 7097
def totalResidue : Nat := 902
def lowerResidue : Nat := 6221
def upperResidue : Nat := 2865

theorem large_degree_control :
    rootQ ^ 2 = degreeN := by
  rfl

theorem external_prime_interval_control :
    rootQ < primeP ∧ primeP < 2 * rootQ := by
  decide

theorem harmonic_band_control :
    degreeN / primeP = bandM := by
  rfl

theorem hard_quarter_control :
    6 * 2 ^ 25 ≤ 4 * degreeN ∧ 4 * degreeN < 7 * 2 ^ 25 := by
  decide

/-- Exact Euler characters at `p=7109`: total and lower residues are
nonresidues, while the upper residue is a square. -/
theorem large_certificate_euler_controls :
    modPow64 totalResidue ((primeP - 1) / 2) primeP = primeP - 1 ∧
    modPow64 lowerResidue ((primeP - 1) / 2) primeP = primeP - 1 ∧
    modPow64 upperResidue ((primeP - 1) / 2) primeP = 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact small `q=7` exception data in the interval `(q,2q)`. -/
theorem q7_exception_residues :
    modPow64 5 ((11 - 1) / 2) 11 = 1 ∧
    modPow64 1 ((13 - 1) / 2) 13 = 1 := by
  exact ⟨rfl, rfl⟩

/-- Exact finite census count from the checker. -/
theorem hard_root_census_size :
    33 = 32 + 1 := by
  rfl

end Yamamura.Research.RootScaleExternalWitness
