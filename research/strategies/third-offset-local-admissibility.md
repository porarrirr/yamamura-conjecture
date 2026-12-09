# Locally admissible quadratic prime candidates for the third band

Refs #1 (target, exploration), #104 (fixed-offset singularity),
#224 (second-band sign pools), and #349 (third-band Frobenius formula).
This is a local-admissibility result, not a prime-value theorem.

Fix (r ≡ 3 mod 8) and an odd root s. Write (P(s)=(s^2+r)/4),
always an odd integer. In #349's nonconstant cases, take the
positive integer seed (D=33B): for the split branch take k=r−4
and (B=6^k+2^k-u_k) (r≥11); for the swapped branch take k=r+4
and (B=6^k+3^8 2^k-3^4u_k) (r≥3).
The sequence is (u_0=2,u_1=-3,u_{k+2}=-3u_{k+1}-12u_k).
Its values are 1 mod 8 from k=2 onward. Since k≥7, each D is
7 mod 8. The integer quadratic invariant
(u_{k+1}^2+3u_{k+1}u_k+12u_k^2=39·12^k) follows immediately
from the recurrence. Completing its square gives (u_k^2≤4·12^k).
Write (B=6^k+c^2 2^k-c u_k), with c=1 or (3^4).
Then
((6^k+c^2 2^k)^2-(c u_k)^2≥(6^k-c^2 2^k)^2>0),
since (3^k ≠ c^2) for the eligible k≡7 mod 8. This proves B>0
for both branches without using a complex field. The exceptional
split r=3 is the constant +1 and is excluded.

## A half-period gives opposite signs in the same branch

Let M be any odd positive multiple of 39 and D (for example
(M=429D), also excluding p=11). For odd s,

    P(s+4M)-P(s)=2Ms+4M².

Thus the two candidates agree mod M and have opposite odd residues
mod 4. By quadratic reciprocity for Jacobi symbols, (J(-39|P)=J(P|39))
for **any positive odd** P. Hence the Frobenius-branch character is
unchanged. On the other hand (D ≡ 3 mod 4), so reciprocity shows

    J(D|P(s+4M)) = -J(D|P(s)).

For coprime candidates this flips +1 and −1 exactly. In particular
within every admissible Frobenius branch, among residues s modulo 8M
avoiding the excluded primes, half are negative, with no independence
assumption on prime factors of the trace seed.

A split residue class exists iff (13∤r) or (r ≢2 mod 3).
A swapped residue class exists iff (13∤r) or (r ≢0 mod 3).
Indeed ((P/39)=(P/3)(P/13)), and ((P/ell)=((s^2+r)/ell)).
At 3 the possible nonzero signs for r mod 3 equal +, both, −
respectively. At 13 if (13 divides r) only + is possible; otherwise
both signs occur: counting ((y-x)(y+x)=r) gives the character
sum −1, with at most two zero terms. At each other odd prime
dividing M choose s=0 if the prime does not divide r, and 1
otherwise. CRT preserves the desired branch and avoids every
prime divisor of M; parity is prescribed separately.

## The selected polynomial has no fixed prime divisor

Choose the negative-sign representative a and set s=a+8Mt.
The corresponding quadratic is

    Q(t)=16M²t²+4aMt+(a²+r)/4.

The two symbols stay constant at every integer t where Q(t)>0,
since Q(t)≡Q(0) mod 4M. No prime dividing 2M divides Q(0).
If another prime divides all Q(0), Q(1), Q(2), it divides
(Q(2)-2Q(1)+Q(0)=32M^2), a contradiction. Thus no prime
divides all polynomial values. The quadratic is irreducible over
the rationals because its discriminant is (-16M^2r<0).

If Q(t) is prime and exceeds r and all exceptional small primes,
the degree (n=(a+8Mt)^2=4Q(t)-r) meets the actual third-band
hypotheses, and #349's criterion certifies its discriminant as a
nonsquare. The argument makes no assertion that Q takes any
prime values, let alone one for a prescribed hard root s.
Bounded lists of offsets still cannot give pointwise primality.

## Exact verification

`ThirdOffsetLocalAdmissibility.lean` independently formalizes the
trace/seed congruences and positivity, Jacobi flip, CRT extension, the negative-sign
progression for every available branch, checks the branch table modulo 39, and formalizes the no-fixed-divisor claim
with a witness t≤2 for each prime. The connection to the
signed-offset norm is the separate pinned #349 result
(`ba86cd69c5bd85f6348e80f8b71d9bf4af7515d6`).
The independent Python control checks 251 branch/offset pairs for
r=3,11,…,1027, 1,004 progression values, and 13,554 small-prime
fixed-divisor controls. It does not assume these values are prime.

~~~sh
lake exe cache get Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol Mathlib.Data.Nat.ChineseRemainder Mathlib.Tactic
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/imports.json
python3 Yamamura/Research/check_third_offset_local_admissibility.py
~~~

## Independent connection to the actual discriminant

Compose the standalone signed-offset work above with the exact formal
third-band sources of #349 at ba86cd69c5bd85f6348e80f8b71d9bf4af7515d6.
From that checkout copy the exact `ThirdOffsetLocalAdmissibility.lean`
file from this PR's `b399db5c18952bdc81780f866fb2f409a49d5da7`.
Save the following as
`Yamamura/Research/ActualThirdOffsetProgressionReplay.lean`.
`lake build Yamamura.Research.ActualThirdOffsetProgressionReplay` passed
(6,639 jobs); `lake env leanchecker --verbose Yamamura.Research.ActualThirdOffsetProgressionReplay`
exited 0. The endpoint depends only on propext, Classical.choice, and
Quot.sound. This verifies the actual discriminant at every sufficiently
large prime value of the selected quadratic, with no assumption asserting
existence of such values.

~~~lean
module
public import Yamamura.Research.ThirdOffsetLocalAdmissibility
import all Yamamura.Research.ThirdOffsetLocalAdmissibility
public import Yamamura.Research.NearFourthThirdBand
import Mathlib.Tactic

@[expose] public section

open Polynomial
open scoped NumberTheorySymbols

namespace Yamamura.Research.ActualThirdOffsetProgressionReplay
open ThirdOffsetLocalAdmissibility NearFourthThirdBand

private theorem trace0 : traceSeq 0=2 := by decide
private theorem trace1 : traceSeq 1= -3 := by decide
private theorem tracestep (j : ℕ) : traceSeq (j+2)= -3*traceSeq (j+1)-12*traceSeq j := by
  rw [traceSeq]

def offsetExponent (r : ℕ) (split : Bool) : ℕ := if split then r-4 else r+4

def actualSeed (r : ℕ) (split : Bool) : ℤ :=
  let k := offsetExponent r split
  if split then 33*(6^k+2^k-traceSeq k) else 33*(6^k+3^8*2^k-3^4*traceSeq k)

def actualModulus (r : ℕ) (split : Bool) : ℕ := 429*(actualSeed r split).toNat

private theorem exponent_mod8 (r : ℕ) (split : Bool) (hr : r%8=3)
    (hsmall : split=true → 11≤r) : offsetExponent r split%8=7 := by
  cases split
  · simp only [offsetExponent,Bool.false_eq_true,ite_false]
    omega
  · have h := hsmall rfl
    simp only [offsetExponent,ite_true]
    omega

theorem actualSeed_pos_mod8 (r : ℕ) (split : Bool) (hr : r%8=3)
    (hsmall : split=true → 11≤r) :
    0<actualSeed r split ∧ actualSeed r split%8=7 := by
  have hk := exponent_mod8 r split hr hsmall
  have hpos := both_seeds_positive traceSeq trace0 trace1 tracestep _ hk
  have hmod := both_seeds_mod_eight traceSeq trace0 trace1 tracestep
    (offsetExponent r split) (by omega)
  cases split
  · exact ⟨hpos.2,hmod.2⟩
  · exact ⟨hpos.1,hmod.1⟩

/-- Actual rational discriminant witness at every sufficiently large prime
value of the selected quadratic. No prime-value hypothesis is asserted. -/
theorem prime_progression_values_witness_actual_discr (r : ℕ) (split : Bool)
    (hr : r%8=3) (hsmall : split=true → 11≤r)
    (havail : r%13≠0 ∨ r%3≠(if split then 2 else 0)) :
    let M := actualModulus r split
    ∃ a : ℕ, a%2=1 ∧
      (∀ p : ℕ, p.Prime → ∃ t≤2, ¬p∣progressionCandidate a r M t) ∧
      (∀ t, (progressionCandidate a r M t).Prime →
        max r 4<progressionCandidate a r M t →
        ¬IsSquare (Yamamura.truncatedLog ((a+8*M*t)^2)).discr) := by
  let D := (actualSeed r split).toNat
  let M := actualModulus r split
  change ∃ a : ℕ, a%2=1 ∧ _ ∧ _
  have ⟨hpos,hmod⟩ := actualSeed_pos_mod8 r split hr hsmall
  have hcast : (D : ℤ)=actualSeed r split := Int.toNat_of_nonneg hpos.le
  have hd : D%4=3 := by have hh : (D:ℤ)%4=3 := by rw [hcast]; omega
                        exact_mod_cast hh
  have hM : M%2=1 := by
    change (429*D)%2=1
    rw [Nat.mul_mod]
    omega
  have h39 : 39∣M := Nat.dvd_mul_right_of_dvd (by decide : 39∣429) D
  have hD : D∣M := dvd_mul_left D 429
  obtain ⟨a,ha,hchars,hnodvd⟩ :=
    negative_progression_of_available_branch r M D split hr hM hd h39 hD havail
  refine ⟨a,ha,hnodvd,?_⟩
  intro t hp hgt
  let p := progressionCandidate a r M t
  let s := a+8*M*t
  let : Fact p.Prime := ⟨hp⟩
  have hs : s%2=1 := by
    dsimp [s]
    rw [show 8*M*t = 8*(M*t) by ring]
    omega
  have he : 4*p=s^2+r := by
    dsimp [p,s]
    rw [progressionCandidate_eq, candidate_mul_four r _ hr hs]
  have hband : 3*p≤s^2 := by change max r 4 < p at hgt; omega
  have hhi : s^2<4*p := by omega
  have hp4 : 4<p := lt_of_le_of_lt (Nat.le_max_right _ _) hgt
  have hpow : s^2<p^2 := lt_trans hhi (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hp4 hp.pos)
  have hpn : 3<p := by omega
  have ⟨hχ,hDχ⟩ := hchars t
  change J(-39 | p) = _ at hχ
  change J(D | p) = _ at hDχ
  rw [← jacobiSym.legendreSym.to_jacobiSym] at hχ hDχ
  rw [hcast] at hDχ
  have hnon := (legendreSym.eq_neg_one_iff p).1 hDχ
  let k := offsetExponent r split
  have hk : k%2=1 := by have h := exponent_mod8 r split hr hsmall; omega
  cases split
  · change ¬IsSquare (Yamamura.truncatedLog (s^2)).discr
    apply discr_nonsquare_swap (p:=p) hp hpn s k hs hband hhi hpow hk
    · have hkd : k=r+4 := rfl
      omega
    · exact hχ
    · simpa only [actualSeed,ite_false,Bool.false_eq_true,Int.cast_mul,Int.cast_sub,
        Int.cast_add,Int.cast_pow,Int.cast_ofNat] using hnon
  · change ¬IsSquare (Yamamura.truncatedLog (s^2)).discr
    apply discr_nonsquare_split (p:=p) hp hpn s k hs hband hhi hpow hk
    · have hh := hsmall rfl
      have hkd : k=r-4 := rfl
      omega
    · exact hχ
    · simpa only [actualSeed,ite_true,Int.cast_mul,Int.cast_sub,
        Int.cast_add,Int.cast_pow,Int.cast_ofNat] using hnon

#print axioms prime_progression_values_witness_actual_discr
end Yamamura.Research.ActualThirdOffsetProgressionReplay
~~~
