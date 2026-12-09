module

namespace Yamamura.Research.ResidualCharacterPrimeBasis

public section

/-- Linear modular exponentiation for the small exact character certificates. -/
def modPowLinear (x k m : Nat) : Nat :=
  match k with
  | 0 => 1 % m
  | k + 1 => (modPowLinear x k m * x) % m

/-- Legendre nonresidue bit at an odd probe. -/
def legendreBit (x p : Nat) : Nat :=
  if modPowLinear (x % p) ((p - 1) / 2) p = p - 1 then 1 else 0

/-- Four-probe character vector at `(3,5,7,11)`. -/
def character4 (x : Nat) : Nat :=
  legendreBit x 3 + 2 * legendreBit x 5 +
    4 * legendreBit x 7 + 8 * legendreBit x 11

/-- Exact positive resultant controls for `n=49`, conductors `7` and `49`. -/
def resultant7N49 : Nat := 284225135700534886054390508767228971673157999066761695300280992734662115057126065572364684594422727980788740788437138385400282081
def resultant49N49 : Nat := 290674198414017871550934723809377378807450017003886389145287879248903617019687760465949112331804269138506378042311649234387807998841635790379901882958969412610616512150481986404302012058597073400712560681351940777574017115729506155284705890117755200427579277107951030038143874172080961100832126841561799393649957149359639171580288028516205906795029208089615204292949049348798008847563832631150734735547679276812939108676110031017999354398923149624570143040015027346888184991064895225082934371579803798958525239833881767665547191883023259877413304699761198427087651122730772194543962376479914380814213135681850057523444362270316770630925540744604930078175637428669898223167147842210640469878731827188774197464826047042052331035908255328454817355802746336853055552124139381359626237028520871583094569075443760515141133789924284904042085968180347417993703749551197094758795581948752043060879625256569839161

theorem actual_n49_mod11_residues :
    resultant7N49 % 11 = 2 ∧ resultant49N49 % 11 = 8 := by
  exact ⟨rfl, rfl⟩

theorem legendre11_nonresidue_controls :
    modPowLinear 2 5 11 = 10 ∧ modPowLinear 8 5 11 = 10 := by
  exact ⟨rfl, rfl⟩

theorem actual_n49_probe11_nonresidues :
    legendreBit resultant7N49 11 = 1 ∧ legendreBit resultant49N49 11 = 1 := by
  exact ⟨rfl, rfl⟩

theorem character_vector_controls :
    character4 13 = 14 ∧ character4 17 = 15 ∧ character4 19 = 12 ∧
    character4 23 = 3 ∧ character4 29 = 9 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Evaluate the xor selected by the low four bits of `mask`. -/
def xorCombo4 (a b c d mask : Nat) : Nat :=
  (if mask % 2 = 1 then a else 0) ^^^
  (if (mask / 2) % 2 = 1 then b else 0) ^^^
  (if (mask / 4) % 2 = 1 then c else 0) ^^^
  (if (mask / 8) % 2 = 1 then d else 0)

/-- Check the fifteen nonzero xor combinations of four vectors. -/
def allXorNonzero4Aux (a b c d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
      let mask := 15 - fuel
      xorCombo4 a b c d mask != 0 && allXorNonzero4Aux a b c d fuel

def allXorNonzero4 (a b c d : Nat) : Bool := allXorNonzero4Aux a b c d 15

theorem greedy_prime_vectors_independent :
    allXorNonzero4 (character4 13) (character4 17) (character4 19) (character4 29) = true := by
  rfl

theorem greedy_prime_basis_cost :
    13 * 17 * 19 * 29 = 121771 := by
  rfl

/-- The actual `n=49` probe-11 columns are equal and nonzero, hence their
one-bit quotient span outside the zero collision space has two nonempty
columns. -/
theorem n49_two_nonzero_private_columns :
    legendreBit resultant7N49 11 = 1 ∧ legendreBit resultant49N49 11 = 1 ∧
    (1 : Nat) ≠ 0 := by
  exact ⟨rfl, rfl, by decide⟩

end

end Yamamura.Research.ResidualCharacterPrimeBasis
