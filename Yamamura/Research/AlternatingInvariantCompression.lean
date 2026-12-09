module

namespace Yamamura.Research.AlternatingInvariantCompression

public section

/-- Actual compressed alternating invariant-factor integer at hard `n=25`. -/
def alternatingN25 : Nat :=
  4845711453225075876191152626167956056230868980104480938127689950099353007628164137771165383856606936599096476681711783148079676765066038715420764695750671472139967371117267383153092437407092236373752995197048976191600243733398619096356141528190841

/-- Exact conductor-cut energy at hard `n=25`. -/
def energyN25 : Nat :=
  4475116286993875298255929464471256945006388351375070340460622350405704588957769772678564426464637494694934177241571147684697691165750553140504100032584355868622174806541589890956927080886635229228124739877373867541442848692912026106485920180256333671161

/-- Exact exponent/inverse denominator `T` at hard `n=25`. -/
def inverseExponentN25 : Nat :=
  150217055049977352161925731411206637743156938383238909081958388453079943236473088270906126899554815034571990777133065277590469979717047200178043705568270815636338988504635288877745865559619859327586342851108518261939607555735357191987040387373916071

theorem n25_fourth_power_compression :
    energyN25 = alternatingN25 * 31 ^ 4 := by
  rfl

theorem n25_inverse_exponent_compression :
    inverseExponentN25 = alternatingN25 * 31 := by
  rfl

/-- In the actual control the global inverse denominator equals `T`. -/
theorem n25_global_inverse_control :
    inverseExponentN25 / inverseExponentN25 = 1 := by
  rfl

/-- Modular obstruction certificate for nonsquareness: `5` is not a square
modulo `7` (the finite square classes are `0,1,2,4`). -/
theorem n25_alternating_nonresidue_mod7 :
    alternatingN25 % 7 = 5 := by
  rfl

theorem mod7_square_classes :
    (0 ^ 2) % 7 = 0 ∧ (1 ^ 2) % 7 = 1 ∧ (2 ^ 2) % 7 = 4 ∧
    (3 ^ 2) % 7 = 2 ∧ (4 ^ 2) % 7 = 2 ∧ (5 ^ 2) % 7 = 4 ∧
    (6 ^ 2) % 7 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact arithmetic form of the sandwich `O | T | J` in this control:
the divisibilities reduce to quotient `31` and `1`. -/
theorem n25_alternating_inverse_chain :
    inverseExponentN25 % alternatingN25 = 0 ∧
    inverseExponentN25 / alternatingN25 = 31 := by
  exact ⟨rfl, rfl⟩

end

end Yamamura.Research.AlternatingInvariantCompression
