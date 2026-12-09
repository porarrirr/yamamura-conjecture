module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 400

namespace Yamamura.Research.CauchySaturation

/-- Absolute value of the Sylvester resultant for the `(2,3,5)` determinant
against the `(2,3,4)` determinant in the exact integer certificate. -/
def resultant235 : ℕ := 1974925501446108035823472622448094121952701887968015932680954761891025088609453318452366703566712791216171171940675098351965951438069648814595188037352560483393448681916943116392407995616581596063739163197240171693469454485436904938826131639172595712

/-- Absolute value of the Sylvester resultant for the `(2,3,6)` determinant
against the `(2,3,4)` determinant in the exact integer certificate. -/
def resultant236 : ℕ := 334745668841552051975258902891184431546288975741763425052350350906589964327106988232554126966360500211812556568399464213188333383674516901806085824195506262448385891190942350806579001429558495717022100632902644055437349704619960800613397572952395067270260170975933910874757915767583961432195072

/-- Absolute value of the Sylvester resultant for the `(2,4,5)` determinant
against the `(2,3,4)` determinant in the exact integer certificate. -/
def resultant245 : ℕ := 11404886090604377613206686645071902926609712259185605678722647406470499635160648017212712965759108626209494466055891536440408909522501691173232646757210293225098642142755911332124565102055629801690005963892945554219161271354627116507656199773807436053809310963354713326897208906467138286387200

/-- Absolute value of the Sylvester resultant for the `(2,4,6)` determinant
against the `(2,3,4)` determinant in the exact integer certificate. -/
def resultant246 : ℕ := 6740316583011723910075687875361967980268419678086703293651206688755823537675371117286738506798170387298871322883292345996857981408172994650331110985458406162360385846827209582142821438430052120727676785097677518111345849009347647297199001996689290033531516826859159318858693314859479746222391913491657869496328753420715438296519212459824984883200

/-- Integer coefficient in the four-resultant Bezout certificate. -/
def bezout235 : ℤ := -343027622621221653814221316767448987039203838324606055751508493571734551276689968593679297692788619607275954135690669042934598073769684810998080495045676888236594329045446727442193221439214148736803729643538011166184870383208151956256876936700977567396214553609439988253594498373302948175039166726821786547012529359851819472407791947831156975770077685033980752700839540454485705821444386891458222502435153795389678303437714298892606115743108351130421603648510675

/-- Integer coefficient in the four-resultant Bezout certificate. -/
def bezout236 : ℤ := 2023787199277393536094081612759715889739655440274879920117516091611433376896397292207019996698484757612983392046886738426083725477340449869238847086758379296405429520871899708106601065395596726834539848781947007805155208948553444528359538082390462215861679677446069826146375314838497235504448987355393373444035150956046542413585579661509132078303521068016676241464293314364832369540642133506403111244956906294345363752

/-- Integer coefficient in the four-resultant Bezout certificate. -/
def bezout245 : ℤ := -812768277876862630432147359655665346940760951384950635942175585481465995914161427756064168749664295533449123029522243380715526101456313232585207357108579711161048604553371779679566922131182109513831

/-- Integer coefficient in the four-resultant Bezout certificate. -/
def bezout246 : ℤ := 113

/-- The fixed integer resultant certificate, recorded as a Bezout linear
combination. Any common integer divisor of the four resultants therefore
divides `2 ^ 378 * 3 ^ 80`; kernel reduction checks the arithmetic identity. -/
theorem resultant_bezout_certificate :
    bezout235 * (resultant235 : ℤ) + bezout236 * (resultant236 : ℤ) + bezout245 * (resultant245 : ℤ) + bezout246 * (resultant246 : ℤ) = (2 ^ 378 * 3 ^ 80 : ℤ) := by
  rfl

/-- A prime larger than `3` cannot divide the resultant gcd. -/
theorem prime_not_dvd_resultant_gcd {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ¬ p ∣ 2 ^ 378 * 3 ^ 80 := by
  intro hdiv
  have hsplit := (hp.dvd_mul).1 hdiv
  rcases hsplit with h2 | h3
  · have hbase : p ∣ 2 := hp.dvd_of_dvd_pow h2
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hbase
    omega
  · have hbase : p ∣ 3 := hp.dvd_of_dvd_pow h3
    have hp3eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 hbase
    omega

/-- Arithmetic endgame of the saturation obstruction. If one prime divides all
four certified Sylvester resultants, that prime is at most `3`; hence a prime
`p > 3` cannot satisfy the simultaneous modular vanishing hypotheses. -/
theorem no_large_prime_divides_all_resultants {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h235 : p ∣ resultant235) (h236 : p ∣ resultant236)
    (h245 : p ∣ resultant245) (h246 : p ∣ resultant246) : False := by
  have z235 : (p : ℤ) ∣ (resultant235 : ℤ) := by exact_mod_cast h235
  have z236 : (p : ℤ) ∣ (resultant236 : ℤ) := by exact_mod_cast h236
  have z245 : (p : ℤ) ∣ (resultant245 : ℤ) := by exact_mod_cast h245
  have z246 : (p : ℤ) ∣ (resultant246 : ℤ) := by exact_mod_cast h246
  have hz : (p : ℤ) ∣ (2 ^ 378 * 3 ^ 80 : ℤ) := by
    rw [← resultant_bezout_certificate]
    apply dvd_add
    apply dvd_add
    apply dvd_add
    · exact dvd_mul_of_dvd_right z235 bezout235
    · exact dvd_mul_of_dvd_right z236 bezout236
    · exact dvd_mul_of_dvd_right z245 bezout245
    · exact dvd_mul_of_dvd_right z246 bezout246
  have hg : p ∣ 2 ^ 378 * 3 ^ 80 := by exact_mod_cast hz
  exact prime_not_dvd_resultant_gcd hp hp3 hg

/-- Once the ordinary capacity endpoint is excluded, the degree bound drops to
the strict Cauchy-interpolation bound. This is the elementary numerical form of
the passage from capacity `r` to `r - 1` for odd `m`. -/
theorem strict_odd_capacity {m d : ℕ} (hmodd : Odd m)
    (hd : d ≤ (m - 1) / 2) (hne : d ≠ (m - 1) / 2) :
    d ≤ (m - 3) / 2 := by
  obtain ⟨k, hk⟩ := hmodd
  omega

end Yamamura.Research.CauchySaturation
