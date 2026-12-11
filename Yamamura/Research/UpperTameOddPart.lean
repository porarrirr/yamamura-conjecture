module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Ring.Nat

public section

namespace Yamamura.UpperTameOddPart

/-- A residue-degree requirement hq cannot fit the harmonic first band if
h² ≥ A. Here the inequalities already include the removed factor X. -/
theorem no_q_multiplied_order (A q h p : ℕ)
    (ha : A ≤ h*h) (hp : h*q+2 ≤ p) :
    A*(q*q) < (h*q+1)*p := by
  have H₁ := Nat.mul_le_mul_right (q*q) ha
  have H₂ := Nat.mul_le_mul_left (h*q+1) hp
  calc
    A*(q*q) ≤ (h*h)*(q*q) := H₁
    _ = (h*q)*(h*q) := by ac_rfl
    _ < (h*q+1)*(h*q+2) := by nlinarith
    _ ≤ (h*q+1)*p := H₂

/-- The two primitive cubic lifts have representative sum q²-1,
so both cannot satisfy the necessary Band-4 cutoff. -/
theorem cubic_shortlist_at_most_one (N x y : ℕ)
    (hN : 2 < N) (hs : x+y+1=N) : ¬ (4*x≤N ∧ 4*y≤N) := by
  omega

/-- A nonzero root of X²+X+1 modulo q² represented by a positive integer
must be above the base q. -/
theorem cubic_rep_above_base (q x : ℕ)
    (hq : 1 < q) (hx : 0 < x) (h : q*q ∣ x*x+x+1) : q < x := by
  have hpos : 0 < x*x+x+1 := by omega
  have hle := Nat.le_of_dvd hpos h
  by_contra! hh
  by_cases he : x=q
  · subst x
    obtain ⟨k,hk⟩ := h
    have hk1 : 1≤k := by
      by_contra! h0
      have : k=0 := by omega
      simp_all
    have hk2 : k≤1 := by
      by_contra! h2
      have hmul := Nat.mul_le_mul_left (q*q) (show 2≤k by omega)
      have : q+1 < q*q := by nlinarith
      omega
    have : k=1 := by omega
    subst k
    omega
  · have hlt : x<q := lt_of_le_of_ne hh he
    have hsq := Nat.mul_le_mul (show x+1≤q by omega) (show x+1≤q by omega)
    nlinarith

/-- Teichmüller lifting only needs indices t with t(h+1)<A. -/
theorem tame_index_bound (A q h p t : ℕ) (_hq : 0<q)
    (hy : t*(q*q)<p) (hp : (h+1)*p≤A*(q*q)) : t*(h+1)<A := by
  have H := Nat.mul_lt_mul_of_pos_left hy (show 0<h+1 by omega)
  by_contra! hc
  have Hc := Nat.mul_le_mul_right (q*q) hc
  have He : (h+1)*(t*(q*q)) = (t*(h+1))*(q*q) := by ac_rfl
  omega

/-- In a q-multiplied order residue class, the lift index satisfies
h ≤ t and th < A; in particular the branch is short for fixed A. -/
theorem lifted_index_bound (A q h p t a : ℕ) (_hq : 0<q)
    (ha : 0<a) (haq : a<q) (hp : p=a+t*q)
    (hlo : h*q+2≤p) (hhi : (h*q+1)*p≤A*(q*q)) :
    h≤t ∧ t*h<A := by
  constructor
  · by_contra! ht
    have H := Nat.mul_le_mul_right q (show t+1≤h by omega)
    rw [Nat.add_mul, one_mul] at H
    omega
  · have H : (h*q)*(t*q) < (h*q+1)*p := by
      calc
        _ ≤ (h*q)*p := Nat.mul_le_mul_left _ (by omega)
        _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have He : (h*q)*(t*q) = (t*h)*(q*q) := by ac_rfl
    by_contra! hc
    have Hc := Nat.mul_le_mul_right (q*q) hc
    omega

/-- Abstract arbitrary-depth calculation, with X=q^i and Y=q^(E-i).
In either valuation branch the ordinary lift index satisfies th<A, and
the layer is empty unless h²q^(2i) < A q^E. -/
theorem arbitrary_layer_bound (A X Y h p t : ℕ)
    (hlo : h*X+2≤p) (hhi : (h*X+1)*p≤A*(X*Y))
    (hraw : t*Y<p) (hh : 0<h) (_hy : 0<Y) :
    t*h<A ∧ h*h*(X*X)<A*(X*Y) := by
  have hp : 0<p := by omega
  have H := Nat.mul_lt_mul_of_pos_right (show h*X<h*X+1 by omega) hp
  have H' : (h*p)*X<A*Y*X := by
    calc
      _ = (h*X)*p := by ac_rfl
      _ < _ := H.trans_le (by simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hhi)
  have H'' : h*p<A*Y := Nat.lt_of_mul_lt_mul_right H'
  constructor
  · have Ht := Nat.mul_lt_mul_of_pos_left hraw hh
    have Hz : (t*h)*Y<A*Y := by
      calc
        _ = h*(t*Y) := by ac_rfl
        _ < _ := Ht.trans H''
    exact Nat.lt_of_mul_lt_mul_right Hz
  · calc
      _ = (h*X)*(h*X) := by ac_rfl
      _ ≤ (h*X)*p := Nat.mul_le_mul_left _ (by omega)
      _ < _ := H.trans_le hhi

theorem cubic_at_most_one_in_layer (N x y : ℕ)
    (hN : 3≤N) (hs : x+y+1=N) : ¬ (3*x<N ∧ 3*y<N) := by
  omega

/-- A negative upper packet not supported by odd exponents at low primes
forces an upper odd valuation above the cutoff. This is deliberately one
packet only; no transfer to the product with the lower packet is used. -/
theorem high_odd_support {ι : Type*} (cutoff : ℕ) (p : ι → ℕ)
    (odd : ι → Prop) (existsOdd : ∃ i, odd i)
    (low : ∀ i, p i ≤ cutoff → ¬ odd i) :
    ∃ i, cutoff < p i ∧ odd i := by
  obtain ⟨i,hi⟩ := existsOdd
  exact ⟨i, lt_of_not_ge (fun h => low i h hi), hi⟩


/-- Kernel-computable repeated squaring with an explicit fuel bound. -/
def powModFuel (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | f+1, e => if e=0 then 1%m else
      (powModFuel b m f (e/2)^2 * b^(e%2))%m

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
    rw [powModFuel, ite_eq_right he, ih _ hf]
    calc
      _ = (((b^(e/2)%m)^2%m) * b^(e%2))%m := (Nat.mod_mul_mod ..).symm
      _ = _ := by
        rw [← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add, show e/2 * 2 + e%2 = e by omega]

def powMod (b e m : ℕ) : ℕ := powModFuel b m 128 e

theorem powMod_correct (b e m : ℕ) (h : e<2^128) :
    powMod b e m = b^e%m := powModFuel_correct b m 128 e h


/-- Executable evaluation of 1+a+…+a^(q−1) modulo a supplied
prime. Primality is checked separately in the number-theoretic replay. -/
def geomAt (q p a : ℕ) : ℕ :=
  if a = 1 then q%p else
    ((powMod a q p+p-1)*powMod ((a+p-1)%p) (p-2) p)%p

def checkProbe (row : ℕ × ℕ × Bool × Bool) : Bool :=
  let (q,p,a,b) := row
  let n := q*q
  let x := p-2
  let z := (p-1)/2
  (n < 3*p && 2*p ≤ n && p < 2^128) &&
    (powMod (geomAt q p x) z p == (if a then p-1 else 1)) &&
    (powMod (geomAt q p (powMod x q p)) z p == (if b then p-1 else 1))

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem band_two_replay_00 :
    [ (7,23,true,false),
      (41,719,true,false),
      (41,701,false,true),
      (641,171233,true,false),
      (641,171203,false,true),
      (40961,699084857,true,true),
      (40961,699084853,false,true),
      (163841,11184947233,true,true),
      (163841,11184947321,true,false),
      (167772161,11728124169420833,true,true),
      (167772161,11728124169420877,true,false),
      (29,373,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_01 :
    [ (29,379,false,true),
      (113,5347,true,true),
      (113,5333,true,false),
      (449,84011,true,true),
      (449,84053,true,false),
      (114689,5480652811,true,true),
      (114689,5480652907,false,true),
      (7340033,22448368517137,true,false),
      (7340033,22448368517233,false,true),
      (469762049,91948492783616057,true,true),
      (469762049,91948492783616071,true,false),
      (337,47339,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_02 :
    [ (337,47353,false,true),
      (673,188753,true,false),
      (673,188729,false,true),
      (2689,3012809,true,true),
      (2689,3012871,true,false),
      (10753,48177923,true,true),
      (10753,48178079,true,false),
      (86017,3082885123,true,true),
      (86017,3082885133,true,false),
      (1376257,789201387539,true,true),
      (1376257,789201387523,true,false),
      (2752513,3156803256377,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_03 :
    [ (2752513,3156803256403,true,false),
      (59,1459,true,false),
      (59,1453,false,true),
      (233,22621,true,true),
      (233,22637,true,false),
      (929,359633,true,true),
      (929,359663,false,true),
      (59393,1469803553,true,false),
      (59393,1469803529,false,true),
      (3892314113,6312545480941240487,true,true),
      (3892314113,6312545480941240391,true,false),
      (79,2617,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_04 :
    [ (79,2609,true,false),
      (157,10273,true,false),
      (157,10303,false,true),
      (83,2887,true,false),
      (83,2879,false,true),
      (83969,2937830453,true,true),
      (83969,2937830429,true,false),
      (21495809,192529085235239,true,true),
      (21495809,192529085235203,false,true),
      (229,21851,true,true),
      (229,21859,false,true),
      (457,87037,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_05 :
    [ (457,87041,true,false),
      (7297,22185931,true,false),
      (7297,22185997,false,true),
      (14593,88731581,true,false),
      (14593,88731541,false,true),
      (58369,1419558401,true,true),
      (58369,1419558487,true,false),
      (3735553,5814315089993,true,true),
      (3735553,5814315090137,false,true),
      (14942209,93029004083227,true,true),
      (14942209,93029004083329,false,true),
      (29884417,372115991429267,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_06 :
    [ (29884417,372115991429131,false,true),
      (1889,1486841,true,false),
      (1889,1486813,false,true),
      (120833,6083589181,true,true),
      (120833,6083589221,false,true),
      (7918845953,26128383844726865983,true,false),
      (7918845953,26128383844726866071,false,true),
      (317,41887,true,false),
      (317,41903,false,true),
      (80897,2726801933,true,false),
      (80897,2726801927,false,true),
      (163,11093,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_07 :
    [ (163,11071,false,true),
      (1297,700937,true,true),
      (1297,700933,false,true),
      (2593,2801573,true,true),
      (2593,2801587,false,true),
      (10369,44798423,true,true),
      (10369,44798459,false,true),
      (331777,45864990763,true,false),
      (331777,45864990733,false,true),
      (2654209,2935343923301,true,true),
      (2654209,2935343923279,false,true),
      (5308417,11741371269181,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_08 :
    [ (5308417,11741371269127,false,true),
      (169869313,12023159791288339,true,true),
      (169869313,12023159791288427,false,true),
      (2717908993,3077928872595947593,true,true),
      (2717908993,3077928872595947933,true,false),
      (10871635969,49246861934356070659,true,true),
      (10871635969,49246861934356070521,false,true),
      (347892350977,50428786611793397022827,true,true),
      (347892350977,50428786611793397022767,false,true),
      (167,11677,true,false),
      (167,11681,false,true),
      (2657,2941567,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_09 :
    [ (2657,2941571,false,true),
      (223,20731,true,true),
      (223,20747,false,true),
      (1777,1315747,true,false),
      (1777,1315729,false,true),
      (29796335617,369925673417042821163,true,true),
      (29796335617,369925673417042821223,true,false),
      (476741369857,94700972388803695083649,true,false),
      (476741369857,94700972388803695083821,false,true),
      (227,21481,true,true),
      (227,21493,false,true),
      (3617,5451137,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_10 :
    [ (3617,5451151,false,true),
      (925697,357047889967,true,true),
      (925697,357047889941,false,true),
      (970662608897,392577458462804326482077,true,true),
      (970662608897,392577458462804326482101,true,false),
      (461,88589,true,false),
      (461,88607,false,true),
      (471041,92449843253,true,true),
      (471041,92449843229,true,false),
      (120586241,6058767299379233,true,true),
      (120586241,6058767299379299,false,true),
      (7717519361,24816710453087437103,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_11 :
    [ (7717519361,24816710453087436853,false,true),
      (937,365839,true,true),
      (937,365851,true,false),
      (1873,1461731,true,true),
      (1873,1461749,true,false),
      (7489,23368847,true,true),
      (7489,23368817,false,true),
      (119809,5980915271,true,true),
      (119809,5980915211,true,false),
      (7667713,24497426104363,true,true),
      (7667713,24497426104351,true,false),
      (125627793409,6575976032005993267231,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_12 :
    [ (125627793409,6575976032005993267267,false,true),
      (239,23801,true,true),
      (239,23833,false,true),
      (953,378449,true,false),
      (953,378439,false,true),
      (15233,96685133,true,true),
      (15233,96685207,false,true),
      (974849,395971072099,true,true),
      (974849,395971072073,false,true),
      (249561089,25950307142860871,true,true),
      (249561089,25950307142860823,false,true),
      (998244353,415204911790162031,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_13 :
    [ (998244353,415204911790161943,false,true),
      (40193,673115563,true,true),
      (40193,673115693,true,false),
      (643073,172309534783,true,true),
      (643073,172309534823,false,true),
      (2572289,2756946124879,true,false),
      (2572289,2756946124813,false,true),
      (2634022913,2890865294253752437,true,false),
      (2634022913,2890865294253752443,false,true),
      (674309865473,189455747780923065631171,true,false),
      (674309865473,189455747780923065630781,false,true),
      (10177,43154807,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_14 :
    [ (10177,43154791,false,true),
      (20353,172601951,true,false),
      (20353,172601953,false,true),
      (81409,2761427257,true,false),
      (81409,2761427287,false,true),
      (41680897,723873822801989,true,true),
      (41680897,723873822801979,true,false),
      (83361793,2895495221739629,true,true),
      (83361793,2895495221739587,false,true),
      (666894337,185311690301112779,true,true),
      (666894337,185311690301112329,true,false),
      (170724950017,12144586899294645125131,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_15 :
    [ (170724950017,12144586899294645125489,false,true),
      (1289,692309,true,true),
      (1289,692353,false,true),
      (5153,11063929,true,true),
      (5153,11063933,false,true),
      (329729,45300505651,true,true),
      (329729,45300505711,true,false),
      (1318913,724804792403,true,true),
      (1318913,724804792339,false,true),
      (653,177677,true,true),
      (653,177679,true,false),
      (2609,2836259,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_16 :
    [ (2609,2836241,false,true),
      (10433,45353149,true,false),
      (10433,45353173,false,true),
      (41729,725545661,true,true),
      (41729,725545631,true,false),
      (667649,185731328017,true,true),
      (667649,185731328089,false,true),
      (42729473,760753276190741,true,false),
      (42729473,760753276190773,false,true),
      (683671553,194752830158930089,true,true),
      (683671553,194752830158929943,true,false),
      (175019917313,12763321440103898808427,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_17 :
    [ (175019917313,12763321440103898808343,true,false),
      (331,45667,true,true),
      (331,45677,true,false),
      (661,182059,true,false),
      (661,182057,false,true),
      (1321,727123,true,true),
      (1321,727121,false,true),
      (5281,11620447,true,false),
      (5281,11620459,false,true),
      (21121,185873629,true,true),
      (21121,185873671,true,false),
      (84481,2973766403,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_18 :
    [ (84481,2973766451,true,false),
      (675841,190317107231,true,true),
      (675841,190317107203,false,true),
      (21626881,194884159078439,true,true),
      (21626881,194884159078681,false,true),
      (5536481281,12771927072859750573,true,true),
      (5536481281,12771927072859750529,true,false),
      (21377,190406737,true,false),
      (21377,190406761,false,true),
      (677,190979,true,true),
      (677,190997,true,false),
      (2768897,3194496081929,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_19 :
    [ (2768897,3194496082009,false,true),
      (11341398017,53594712075004805189,true,true),
      (11341398017,53594712075004805231,true,false),
      (57089,1357980809,true,false),
      (57089,1357980839,false,true),
      (228353,21727121951,true,true),
      (228353,21727121959,true,false),
      (935329793,364517425697259631,true,false),
      (935329793,364517425697259677,false,true),
      (1801,1351523,true,false),
      (1801,1351541,false,true),
      (14401,86412013,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_20 :
    [ (14401,86412149,false,true),
      (57601,1382448031,true,true),
      (57601,1382448043,true,false),
      (115201,5529696023,true,true),
      (115201,5529696001,false,true),
      (921601,353895168007,true,true),
      (921601,353895168019,false,true),
      (1843201,1415579136073,true,true),
      (1843201,1415579136001,true,false),
      (3686401,5662313472353,true,false),
      (3686401,5662313472047,false,true),
      (117964801,5798205947904121,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_21 :
    [ (117964801,5798205947904023,false,true),
      (943718401,371085175160832109,true,true),
      (943718401,371085175160832329,true,false),
      (966367641601,389111007805616160768157,true,true),
      (966367641601,389111007805616160768271,true,false),
      (464897,90053841961,true,true),
      (464897,90053842009,false,true),
      (7438337,23053690552411,true,true),
      (7438337,23053690552553,false,true),
      (14657,89511523,true,false),
      (14657,89511551,false,true),
      (463,89329,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_22 :
    [ (463,89363,false,true),
      (3697,5694989,true,false),
      (3697,5694971,false,true),
      (7393,22773643,true,true),
      (7393,22773551,true,false),
      (29569,364302473,true,true),
      (29569,364302439,true,false),
      (118273,5828542763,true,false),
      (118273,5828542729,false,true),
      (473089,93255500861,true,true),
      (473089,93255500963,false,true),
      (946177,373021214809,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_23 :
    [ (946177,373021214833,false,true),
      (1892353,1492083281951,true,false),
      (1892353,1492083281921,false,true),
      (7569409,23873313587329,true,false),
      (7569409,23873313587237,false,true),
      (31004295169,400527632886031974439,true,true),
      (31004295169,400527632886031974481,true,false),
      (467,90887,true,true),
      (467,90901,false,true),
      (7457,23169547,true,true),
      (7457,23169539,true,false),
      (119297,5929905929,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_24 :
    [ (119297,5929906043,true,false),
      (1908737,1518032056379,true,false),
      (1908737,1518032056367,false,true),
      (30539777,388615824670753,true,true),
      (30539777,388615824670757,true,false),
      (7818182657,25468325024256491539,true,false),
      (7818182657,25468325024256491659,false,true),
      (941,369007,true,true),
      (941,368957,true,false),
      (3761,5893859,true,true),
      (3761,5893807,false,true),
      (60161,1508060923,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_25 :
    [ (60161,1508060833,false,true),
      (240641,24128371207,true,false),
      (240641,24128371271,false,true),
      (962561,386051532829,true,true),
      (962561,386051532817,true,false),
      (3850241,6176814899207,true,true),
      (3850241,6176814899273,false,true),
      (246415361,25300220890316873,true,true),
      (246415361,25300220890316863,true,false),
      (985661441,404803531780915259,true,false),
      (985661441,404803531780915213,false,true),
      (3942645761,6476856498638028817,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_26 :
    [ (3942645761,6476856498638028829,false,true),
      (1009317314561,424467267280261926092833,true,false),
      (1009317314561,424467267280261926092903,false,true),
      (3793,5994589,true,true),
      (3793,5994551,false,true),
      (242689,24540812809,true,false),
      (242689,24540812801,false,true),
      (1913,1524829,true,true),
      (1913,1524827,false,true),
      (7649,24378037,true,true),
      (7649,24378019,true,false),
      (30593,389971531,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_27 :
    [ (30593,389971709,false,true),
      (31326209,408888070963457,true,false),
      (31326209,408888070963271,false,true),
      (128312147969,6860003048507729510633,true,true),
      (128312147969,6860003048507729510441,false,true),
      (513248591873,109760048774840550686851,true,false),
      (513248591873,109760048774840550687101,false,true),
      (631,165901,true,true),
      (631,165931,true,false),
      (2521,2648101,true,true),
      (2521,2648123,false,true),
      (20161,169360853,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_28 :
    [ (20161,169360837,true,false),
      (161281,10838150623,true,false),
      (161281,10838150489,false,true),
      (330301441,45457934136115247,true,true),
      (330301441,45457934136115283,false,true),
      (1321205761,727326942874828973,true,false),
      (1321205761,727326942874828819,false,true),
      (42278584321,744782788411627929727,true,true),
      (42278584321,744782788411627929673,true,false),
      (40577,686038729,true,false),
      (40577,686038777,false,true),
      (649217,175617797129,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_29 :
    [ (649217,175617797137,false,true),
      (1277,679487,true,true),
      (1277,679501,true,false),
      (326657,44460331661,true,false),
      (326657,44460331583,false,true),
      (83623937,2913734516408477,true,false),
      (83623937,2913734516408333,false,true),
      (643,172279,true,true),
      (643,172283,true,false),
      (10273,43972963,true,true),
      (10273,43972741,true,false),
      (647,174443,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_30 :
    [ (647,174431,false,true),
      (10337,44522341,true,false),
      (10337,44522327,false,true),
      (1301,705259,true,false),
      (1301,705269,false,true),
      (5324801,11813960704003,true,true),
      (5324801,11813960704067,true,false),
      (85196801,3024372875264183,true,true),
      (85196801,3024372875264017,false,true),
      (2617,2853673,true,true),
      (2617,2853659,true,false),
      (5233,11410153,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_31 :
    [ (5233,11410121,false,true),
      (20929,182509609,true,true),
      (20929,182509627,false,true),
      (10715137,47839233720337,true,true),
      (10715137,47839233720371,false,true),
      (351113576449,51366976486169903104019,true,true),
      (351113576449,51366976486169903104027,true,false),
      (659,181003,true,true),
      (659,180959,true,false),
      (2633,2888671,true,false),
      (2633,2888629,false,true),
      (10529,46191671,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_32 :
    [ (10529,46191619,false,true),
      (168449,11822944013,true,true),
      (168449,11822944027,true,false),
      (673793,189165419593,true,true),
      (673793,189165419551,true,false),
      (10780673,48426212638733,true,false),
      (10780673,48426212638789,false,true),
      (44157632513,812456878813814456539,true,false),
      (44157632513,812456878813814456389,false,true),
      (5297,11690977,true,true),
      (5297,11690933,true,false),
      (84737,2991816449,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_33 :
    [ (84737,2991816367,true,false),
      (1355777,765888030827,true,true),
      (1355777,765888030767,false,true),
      (347078657,50193164227051613,true,true),
      (347078657,50193164227051609,false,true),
      (88852135937,3289459191902969529131,true,true),
      (88852135937,3289459191902969528323,false,true),
      (10657,47321627,true,true),
      (10657,47321569,false,true),
      (21313,189268349,true,true),
      (21313,189268369,false,true),
      (170497,12112177933,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_34 :
    [ (170497,12112177921,false,true),
      (87293953,3175097595986023,true,true),
      (87293953,3175097595985981,false,true),
      (11173625857,52020797830091243761,true,true),
      (11173625857,52020797830091243609,true,false),
      (175636481,12853405607526559,true,true),
      (175636481,12853405607526413,true,false),
      (2810183681,3290471800399462643,true,true),
      (2810183681,3290471800399462423,false,true),
      (179851755521,13477772484993980825647,true,true),
      (179851755521,13477772484993980825663,true,false),
      (5393,12118543,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_35 :
    [ (5393,12118529,false,true),
      (21569,193842419,true,true),
      (21569,193842401,true,false),
      (345089,49619340857,true,true),
      (345089,49619340829,true,false),
      (22615687169,213112210885863014413,true,true),
      (22615687169,213112210885863014423,true,false),
      (887,327839,true,true),
      (887,327823,true,false),
      (7121,21128633,true,true),
      (7121,21128621,true,false),
      (113921,5407497611,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_36 :
    [ (113921,5407497629,false,true),
      (455681,86518822417,true,false),
      (455681,86518822409,false,true),
      (1866465281,1451538602157670483,true,true),
      (1866465281,1451538602157670849,true,false),
      (1789,1333597,true,false),
      (1789,1333571,false,true),
      (29294593,357572157931531,true,false),
      (29294593,357572157931523,false,true),
      (234356737,22884616740536429,true,true),
      (234356737,22884616740536377,false,true),
      (468713473,91538466571550777,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_37 :
    [ (468713473,91538466571550743,false,true),
      (3749707777,5858461838705950763,true,true),
      (3749707777,5858461838705950819,false,true),
      (3593,5379029,true,true),
      (3593,5379113,false,true),
      (14369,86028401,true,true),
      (14369,86028433,false,true),
      (58851329,1443116218777601,true,true),
      (58851329,1443116218777643,false,true),
      (15065939969,94576061312296550417,true,false),
      (15065939969,94576061312296550563,false,true),
      (1847297,1421877586061,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_38 :
    [ (1847297,1421877585943,true,false),
      (7566524417,23855121563773829297,true,true),
      (7566524417,23855121563773829257,false,true),
      (907,342791,true,true),
      (907,342799,true,false),
      (463873,89657566783,true,true),
      (463873,89657566807,true,false),
      (29687809,367235834675239,true,false),
      (29687809,367235834675317,false,true),
      (118751233,5875773057925193,true,true),
      (118751233,5875773057925231,true,false),
      (950009857,376049470165483649,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_39 :
    [ (950009857,376049470165483619,false,true),
      (911,345811,true,false),
      (911,345803,false,true),
      (14561,88342817,true,false),
      (14561,88342819,false,true),
      (232961,22612844861,true,true),
      (232961,22612844909,true,false),
      (14909441,92621429555279,true,false),
      (14909441,92621429555201,false,true),
      (59637761,1481942723788979,true,true),
      (59637761,1481942723788931,false,true),
      (116993,5703067553,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_40 :
    [ (116993,5703067543,true,false),
      (122675003393,6270481857280233963659,true,true),
      (122675003393,6270481857280233963571,false,true),
      (919,351959,true,true),
      (919,351931,true,false),
      (3673,5621249,true,false),
      (3673,5621311,false,true),
      (235009,23012179231,true,true),
      (235009,23012179219,false,true),
      (120324097,6032453466193967,true,true),
      (120324097,6032453466193993,true,false),
      (240648193,24129813664235623,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_41 :
    [ (240648193,24129813664235771,false,true),
      (962592769,386077016221286477,true,false),
      (962592769,386077016221286483,false,true),
      (246423748609,25301943282713178931313,true,true),
      (246423748609,25301943282713178931211,false,true),
      (14753,90688069,true,true),
      (14753,90687937,true,false),
      (59009,1450859269,true,true),
      (59009,1450859279,false,true),
      (60424193,1521284624875537,true,false),
      (60424193,1521284624875541,false,true),
      (29633,365881147,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_42 :
    [ (29633,365881141,false,true),
      (118529,5853801631,true,false),
      (118529,5853801649,false,true),
      (497142464513,102979429175858110136363,true,true),
      (497142464513,102979429175858110136369,false,true),
      (1861,1443073,true,true),
      (1861,1443067,false,true),
      (29761,369048817,true,true),
      (29761,369048803,true,false),
      (238081,23617734401,true,false),
      (238081,23617734403,false,true),
      (975175681,396236503672422473,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_43 :
    [ (975175681,396236503672422461,false,true),
      (244842497,24978270140497991,true,false),
      (244842497,24978270140497969,false,true),
      (1877,1467989,true,false),
      (1877,1468079,false,true),
      (3769,5918921,true,true),
      (3769,5918953,false,true),
      (7537,23669407,true,true),
      (7537,23669329,false,true),
      (15073,94664767,true,true),
      (15073,94664747,false,true),
      (60289,1514484823,true,false) ].all checkProbe = true := by decide

theorem band_two_replay_44 :
    [ (60289,1514484833,false,true),
      (120577,6057838729,true,true),
      (120577,6057838763,true,false),
      (964609,387696051221,true,true),
      (964609,387696051269,true,false),
      (61734913,1587999784632551,true,true),
      (61734913,1587999784632511,false,true),
      (493879297,101631983335505999,true,false),
      (493879297,101631983335506031,false,true),
      (947,373693,true,true),
      (947,373753,true,false),
      (15137,95470399,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_45 :
    [ (15137,95470339,true,false),
      (1901,1505773,true,true),
      (1901,1505761,false,true),
      (31876710401,423385277495508992009,true,false),
      (31876710401,423385277495508992029,false,true),
      (30529,388341641,true,true),
      (30529,388341607,true,false),
      (61057,1553315567,true,false),
      (61057,1553315563,false,true),
      (7815169,25448694374401,true,true),
      (7815169,25448694374489,true,false),
      (15630337,101794764472399,true,true) ].all checkProbe = true := by decide

theorem band_two_replay_46 :
    [ (15630337,101794764472403,false,true),
      (125042689,6514864196812819,true,false),
      (125042689,6514864196812843,false,true),
      (64021856257,1707832532746654187561,true,false),
      (64021856257,1707832532746654187669,false,true) ].all checkProbe = true := by decide

end Yamamura.UpperTameOddPart
