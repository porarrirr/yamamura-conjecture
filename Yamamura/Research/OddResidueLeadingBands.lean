module

public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Card

/-!
# Small quotient-ring certificates for odd-degree residue bands

Coefficient lists are in ascending order. The displayed monic modulus
is represented by its lower coefficients. The paper strategy explains
the link to residue degrees and the actual cyclotomic norm.
-/

public section

namespace Yamamura.OddResidueLeadingBands

def zeros (g : List ℕ) : List ℕ := List.replicate g.length 0

def one (g : List ℕ) : List ℕ := 1 :: List.replicate (g.length - 1) 0

def xvar (g : List ℕ) : List ℕ := 0 :: 1 :: List.replicate (g.length - 2) 0

def shift (m : ℕ) (g u : List ℕ) : List ℕ :=
  let top := u.getLastD 0
  List.zipWith (fun a b => (a + m - top * b % m) % m)
    ((0 :: u).take g.length) g

def addScaled (m c : ℕ) (u v : List ℕ) : List ℕ :=
  List.zipWith (fun a b => (a + c*b) % m) u v

def mul (m : ℕ) (g u v : List ℕ) : List ℕ :=
  ((v.foldl (fun (st : List ℕ × List ℕ) c =>
    (addScaled m c st.1 st.2, shift m g st.2)) (zeros g,u)).1)

def powStep (m : ℕ) (g : List ℕ) (u : List ℕ) (e : ℕ) (v : List ℕ) : ℕ → List ℕ
  | 0 => v
  | fuel + 1 =>
    if e = 0 then v
    else powStep m g (mul m g u u) (e/2)
      (if e%2 = 1 then mul m g v u else v) fuel

def xPow (m : ℕ) (g : List ℕ) (e : ℕ) : List ℕ :=
  powStep m g (xvar g) e (one g) 22

def invStep (m b e a : ℕ) : ℕ → ℕ
  | 0 => a
  | fuel + 1 =>
    if e = 0 then a
    else invStep m (b*b % m) (e/2) (if e%2 = 1 then a*b % m else a) fuel

def coeff (p j : ℕ) : ℕ :=
  if j % p = 0 then invStep (p*p) (j/p) (p*(p-1)-1) 1 12
  else p * invStep (p*p) j (p*(p-1)-1) 1 12 % (p*p)

def band (p D : ℕ) (g : List ℕ) : List (List ℕ) :=
  (((List.range (p*(D+1)-1)).foldl
    (fun (st : List ℕ × List ℕ × List (List ℕ)) k =>
      let j := k+1
      let w := addScaled (p*p) (coeff p j) st.1 st.2.1
      (w, shift (p*p) g st.2.1,
        if p*D ≤ j then w :: st.2.2 else st.2.2))
    (zeros g,xvar g,[])).2.2).reverse

def nonzeroDepthOne (p : ℕ) (r : List ℕ) : Bool :=
  r.all (fun c => c % p = 0) && r.any (fun c => c != 0)

def cubicMod : List ℕ := [4,2,10]
def cubicLift : List ℕ := [147,132,88]
def quinticMod : List ℕ := [6,3,2,7,10]
def quinticLift : List ℕ := [94,3,46,29,120]

theorem cubic_order_certificate :
    xPow 13 cubicMod 549 = one cubicMod ∧
    xPow 13 cubicMod 183 ≠ one cubicMod ∧
    xPow 13 cubicMod 9 ≠ one cubicMod ∧
    xPow 169 cubicLift 549 = one cubicLift := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem quintic_order_certificate :
    xPow 11 quinticMod 80525 = one quinticMod ∧
    xPow 11 quinticMod 16105 ≠ one quinticMod ∧
    xPow 11 quinticMod 25 ≠ one quinticMod ∧
    xPow 121 quinticLift 80525 = one quinticLift := by decide

set_option maxRecDepth 16000 in
theorem cubic_band_certificate :
    (band 13 4 cubicLift).length = 13 ∧
    (band 13 4 cubicLift).all (nonzeroDepthOne 13) = true := by decide

set_option maxRecDepth 16000 in
theorem quintic_band_certificate :
    (band 11 6 quinticLift).length = 11 ∧
    (band 11 6 quinticLift).all (nonzeroDepthOne 11) = true := by decide

theorem cubic_square_q3 :
    6 * 1048576 ≤ 4 * (1281 ^ 2) ∧
    4 * (1281 ^ 2) < 7 * 1048576 ∧ (1281 ^ 2) % 549 = 0 := by norm_num

theorem quintic_square_q3 :
    6 * 1099511627776 ≤ 4 * (1336715 ^ 2) ∧
    4 * (1336715 ^ 2) < 7 * 1099511627776 ∧
    (1336715 ^ 2) % 80525 = 0 := by norm_num

/-- A gap of f+1 between successive surviving children gives the claimed
uniform cap on the number of children. -/
theorem spaced_child_count (s : Finset ℕ) (p f : ℕ)
    (hp : ∀ i ∈ s, i < p)
    (hgap : ∀ i ∈ s, ∀ j ∈ s, i < j → i + (f+1) ≤ j) :
    s.card ≤ 1 + (p-1)/(f+1) := by
  have small (i j : ℕ) (hs : i/(f+1) = j/(f+1)) : j < i+(f+1) := by
    have hj : j % (f+1) < f+1 := Nat.mod_lt j (Nat.succ_pos f)
    have hji := Nat.mod_add_div j (f+1)
    have hii := Nat.mod_add_div i (f+1)
    rw [← hs] at hji
    omega
  have hinj : Set.InjOn (fun i : ℕ => i/(f+1)) (s : Set ℕ) := by
    intro i hi j hj h
    by_contra e
    rcases lt_or_gt_of_ne e with e | e
    · exact (Nat.not_le_of_gt (small i j h)) (hgap i hi j hj e)
    · exact (Nat.not_le_of_gt (small j i h.symm)) (hgap j hj i hi e)
  have hsub : s.image (fun i => i/(f+1)) ⊆ Finset.range (1+(p-1)/(f+1)) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    have hle : i ≤ p-1 := by have := hp i hi; omega
    have := Nat.div_le_div_right (c := f+1) hle
    omega
  calc
    s.card = (s.image (fun i => i/(f+1))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (1+(p-1)/(f+1))).card := Finset.card_le_card hsub
    _ = _ := Finset.card_range _

/-- In a prime-square scale, the short log at a smaller prime has a
leading digit with cubic size below the degree. -/
theorem digit_cubic_bound (D p q : ℕ) (hD : 0 < D) (hDp : D < p)
    (hscale : D * p ^ 2 ≤ q ^ 2) :
    D ^ 3 < q ^ 2 := by
  have hs : D ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hDp (by decide)
  calc
    D^3 = D * D^2 := by simp [pow_succ, mul_comm]
    _ < D * p^2 := Nat.mul_lt_mul_of_pos_left hs hD
    _ ≤ q^2 := hscale

end Yamamura.OddResidueLeadingBands
