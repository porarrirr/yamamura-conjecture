module

public import Yamamura.Research.PrimePowerCubicOrbitData
public import Yamamura.Research.PrimePowerHenselOrbitEnd
public import Yamamura.Research.ElevenHenselOrbitGalois
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.PrimePowerCubicOrbitExamples

open Polynomial
open PrimePowerHenselOrbitCertificates PrimePowerHenselOrbitEnd

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem thirteen_active_discriminant (s e : ℕ) (he : 1≤e) (hs : s%2=1)
    (hp : s%13≠0) (hlo : 4*13^e≤s^2) (hhi : s^2<5*13^e) (ht : 183∣s) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  apply discr_nonsquare_of_active_orbit thirteenOrbit thirteen_certified e s he hs hp hlo hhi
  exact (show thirteenOrbit.T∣183^2 by decide).trans (pow_dvd_pow_of_dvd ht 2)

theorem twentyNine_active_discriminant (s e : ℕ) (he : 1≤e) (hs : s%2=1)
    (hp : s%29≠0) (hlo : 4*29^e≤s^2) (hhi : s^2<5*29^e) (ht : 6097∣s) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr :=
  discr_nonsquare_of_active_orbit twentyNineOrbit twentyNine_certified e s he hs hp hlo hhi
    (ht.trans (dvd_pow_self _ (by decide)))

theorem thirteen_active_symmetric (s e : ℕ) (he : 1≤e) (hs : s%2=1)
    (hp : s%13≠0) (hlo : 4*13^e≤s^2) (hhi : s^2<5*13^e) (ht : 183∣s) :
    Nonempty ((Yamamura.truncatedLog (s^2)).Gal ≃* Equiv.Perm (Fin (s^2))) := by
  have hp' : 13≤13^e := by simpa using (Nat.pow_le_pow_right (by decide : 0<13) he)
  exact ElevenHenselOrbitGalois.galois_of_nonsquare (by omega)
    (thirteen_active_discriminant s e he hs hp hlo hhi ht)

theorem twentyNine_active_symmetric (s e : ℕ) (he : 1≤e) (hs : s%2=1)
    (hp : s%29≠0) (hlo : 4*29^e≤s^2) (hhi : s^2<5*29^e) (ht : 6097∣s) :
    Nonempty ((Yamamura.truncatedLog (s^2)).Gal ≃* Equiv.Perm (Fin (s^2))) := by
  have hp' : 29≤29^e := by simpa using (Nat.pow_le_pow_right (by decide : 0<29) he)
  exact ElevenHenselOrbitGalois.galois_of_nonsquare (by omega)
    (twentyNine_active_discriminant s e he hs hp hlo hhi ht)

theorem thirteen_q3_example :
    6*2^20≤4*(1281:ℕ)^2 ∧ 4*(1281:ℕ)^2<7*2^20 ∧
      Nonempty ((Yamamura.truncatedLog (1281^2)).Gal ≃* Equiv.Perm (Fin (1281^2))) :=
  ⟨by decide,by decide,thirteen_active_symmetric 1281 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem twentyNine_q3_example :
    6*2^45≤4*(7627347:ℕ)^2 ∧ 4*(7627347:ℕ)^2<7*2^45 ∧
      Nonempty ((Yamamura.truncatedLog (7627347^2)).Gal ≃* Equiv.Perm (Fin (7627347^2))) :=
  ⟨by decide,by decide,twentyNine_active_symmetric 7627347 9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩


local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

theorem thirtySeven_active_symmetric (s e : ℕ) (he : 1≤e) (hs : s%2=1)
    (hp : s%37≠0) (hlo : 4*37^e≤s^2) (hhi : s^2<5*37^e) (ht : 4221∣s) :
    Nonempty ((Yamamura.truncatedLog (s^2)).Gal ≃* Equiv.Perm (Fin (s^2))) := by
  have hp' : 37≤37^e := by simpa using (Nat.pow_le_pow_right (by decide : 0<37) he)
  have hD := discr_nonsquare_of_active_orbit thirtySevenOrbit thirtySeven_certified e s he hs hp hlo hhi
    ((show thirtySevenOrbit.T∣4221^2 by decide).trans (pow_dvd_pow_of_dvd ht 2))
  exact ElevenHenselOrbitGalois.galois_of_nonsquare (by omega) hD

theorem thirtySeven_q3_example :
    6*2^38≤4*(645813:ℕ)^2 ∧ 4*(645813:ℕ)^2<7*2^38 ∧
      Nonempty ((Yamamura.truncatedLog (645813^2)).Gal ≃* Equiv.Perm (Fin (645813^2))) :=
  ⟨by decide,by decide,thirtySeven_active_symmetric 645813 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem fortyOne_active_symmetric (s e : ℕ) (he : 1≤e) (hs : s%2=1)
    (hp : s%41≠0) (hlo : 4*41^e≤s^2) (hhi : s^2<5*41^e) (ht : 8615∣s) :
    Nonempty ((Yamamura.truncatedLog (s^2)).Gal ≃* Equiv.Perm (Fin (s^2))) := by
  have hp' : 41≤41^e := by simpa using (Nat.pow_le_pow_right (by decide : 0<41) he)
  have hD := discr_nonsquare_of_active_orbit fortyOneOrbit fortyOne_certified e s he hs hp hlo hhi
    ((show fortyOneOrbit.T∣8615^2 by decide).trans (pow_dvd_pow_of_dvd ht 2))
  exact ElevenHenselOrbitGalois.galois_of_nonsquare (by omega) hD

theorem fortyOne_q3_example :
    6*2^39≤4*(921805:ℕ)^2 ∧ 4*(921805:ℕ)^2<7*2^39 ∧
      Nonempty ((Yamamura.truncatedLog (921805^2)).Gal ≃* Equiv.Perm (Fin (921805^2))) :=
  ⟨by decide,by decide,fortyOne_active_symmetric 921805 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end Yamamura.Research.PrimePowerCubicOrbitExamples
