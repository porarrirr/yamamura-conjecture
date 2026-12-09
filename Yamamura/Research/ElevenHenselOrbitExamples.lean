module
public import Yamamura.Research.ElevenHenselOrbitEnd
public import Yamamura.Research.ElevenHenselOrbitTables
@[expose] public section
namespace Yamamura.Research.ElevenHenselOrbitEnd
open ElevenHenselOrbitCertificates

/-- Order 80525 divides s² whenever 16105 divides s. -/
theorem sixth_active_of_16105_dvd (s e : ℕ) (he : 1≤e) (hs : s%2=1)
    (hs11 : s%11≠0) (hlo : 6*11^e≤s^2) (hhi : s^2<7*11^e) (ht : 16105∣s) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  apply discr_nonsquare_of_active_orbit sixOrbit six_certified e s he hs hs11 hlo hhi
  exact (show sixOrbit.T∣16105^2 by decide).trans (pow_dvd_pow_of_dvd ht 2)

/-- A genuine odd-degree nonsplit orbit in the eighth band. -/
theorem eighth_active_of_9743585_dvd (s e : ℕ) (he : 1≤e) (hs : s%2=1)
    (hs11 : s%11≠0) (hlo : 8*11^e≤s^2) (hhi : s^2<9*11^e) (ht : 9743585∣s) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr :=
  discr_nonsquare_of_active_orbit eightOrbit eight_certified e s he hs hs11 hlo hhi (ht.trans (dvd_pow_self _ (by decide)))

theorem hard_six_example :
    6*2^40≤4*(1336715:ℕ)^2 ∧ 4*(1336715:ℕ)^2<7*2^40 ∧
      ¬ IsSquare (Yamamura.truncatedLog (1336715^2)).discr := by
  exact ⟨by decide,by decide,sixth_active_of_16105_dvd 1336715 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem hard_eight_example :
    6*2^68≤4*(22127681535:ℕ)^2 ∧ 4*(22127681535:ℕ)^2<7*2^68 ∧
      ¬ IsSquare (Yamamura.truncatedLog (22127681535^2)).discr := by
  exact ⟨by decide,by decide,eighth_active_of_9743585_dvd 22127681535 19
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end Yamamura.Research.ElevenHenselOrbitEnd
