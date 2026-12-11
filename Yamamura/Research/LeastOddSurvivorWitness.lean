module

public import Mathlib.Data.Nat.ModEq

public section

namespace Yamamura.Research.LeastOddSurvivorWitness

/-- A fixed root progression also fixes the square exponent in each local period. -/
theorem squareExponentTransport {s r M T : Nat} (h : s ≡ r [MOD M])
    (hT : T ∣ M) : s^2 % T = r^2 % T :=
  (h.of_dvd hT).pow 2

def seed : Nat :=
  240357480977733541556286116101042456235981681325764126171156296281111549120084124002034606994062769

def r17 : Nat := seed + 5492
def r19 : Nat := seed + 564
def r23 : Nat := seed + 8*18305816253365440800
def r37 : Nat := seed + 962

def casesList : List (Nat × Nat × Nat) :=
  [(r17,79328720671200,74983227918661),
   (r19,10074747525242400,2454844848049733),
   (r23,18305816253365440800,3014804354895526769),
   (r37,436470684634636564159499931846016312701216940654492800,
     343729455258737374618651336744387754735071107118175731)]

theorem reducedRootClasses :
    (casesList.all fun (s,M,r) => decide (s%M = r ∧ Nat.Coprime r M)) = true := by
  decide

def bands : List (Nat × Nat × Nat) :=
  [(5,281,2),(7,232,5),(11,188,9),(13,176,5),(17,159,13),
   (19,153,12),(23,144,4),(29,134,6),(31,131,24),(37,125,5)]

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 2048 in
theorem sharedBandArithmetic :
    ([r17,r19,r23,r37].all fun s =>
      decide (3*2^652 < s^2 ∧ s^2 < 7*2^651) &&
      (bands.all fun (p,e,b) => decide (b*p^e < s^2 ∧ s^2 < (b+1)*p^e))) = true := by
  decide

/-- Legendre signs of the units computed by the separate polynomial replay. -/
theorem witnessUnitArithmetic :
    (5 : Nat)^8%17 = 16 ∧ 3^9%19 = 18 ∧ 10^11%23 = 22 ∧ 29^18%37 = 36 := by
  decide

end Yamamura.Research.LeastOddSurvivorWitness
