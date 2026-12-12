# Above-degree signed cubic cancellation occurs in an actual single conductor

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7560844380)), #62/#73/#181 (earlier ordinary pair collisions), #433/#449/#453/#459 (stripping and size/sector cuts), #465/#466 (signed reciprocity). Primary role: refutation research. No change to the selected route.

## Exact refuted auxiliary implication

The Q3 dyadic cubic cut of #465 produces an odd pair if the rational
discriminant is square and the selected column has even total. One possible
way to close that argument was to exclude all actual cases with

1. a rational prime \(p>n\),
2. exactly two odd places of the actual pushforward \(T\) in the cubic field,
3. opposite residues of the **same** ratio \(\beta_j\) whose dyadic contrast
   is 1.

The following counterexample also has both odd places from the same actual
high conductor, two depth-one values, and trivial cyclotomic Frobenius.
Thus a restriction to these simpler sectors cannot restore this implication.
This is not a counterexample to discriminant nonsquareness.

## Actual exact data

Take \(n=327^2=106929\), \(q=109\), \(p=213859=2n+1\), \(M=2^{16}\).
Then \(6M\le4n<7M\), and \(p\) is prime.
The order of 4 modulo \(p\) is \(n\), so all critical points are visible
over \(\mathbb F_p\). The complete gcd of the actual \(F_n\) with
\(G_n=(X^n-1)/(X-1)\) is
\[
 (X-168354)(X-129298).
\]
Both roots have exact order \(d=35643=3q^2=n/3\) and therefore belong to
the same actual conductor. Their values modulo \(p^2\) are \(201986p\)
and \(60269p\). For a lift of either critical root the mod-\(p^2\) value
does not change: the displacement is a multiple of \(p\), its square
vanishes, and the derivative is zero modulo \(p\). The normalized
resultant valuation, and hence discriminant valuation, is exactly 2.

For the cubic field of conductor 109, use labels given by the cubic
class of 6 and Gaussian periods \(\eta_0,\eta_1,\eta_2\).
For \(\gamma_j=-\eta_j-\eta_{j+1}\) with indices mod 3,
\(|N\gamma_0|=32\) and the mod-2 multiplication rank is two.
Thus each \(\gamma_j\) has valuation five at a different dyadic
place and zero elsewhere. The actual square degree has no other prime factor
except 3, and \([3]\) is class 1. Formula #465 gives
\(\tau=\eta_0+\eta_1\), yielding the vector \((0,1,1)\) in the
order of the \(\gamma_j\)-places. In particular the contrast for
\(\beta_2=\gamma_2/\gamma_0\) is 1.

To label a reduced critical root \(z\), specialize the conductor generator
\(\zeta_d\mapsto z\). The image of \(\zeta_q\) is **\(z^{d/q}\)**, not
\(z^{n/q}\); the latter would introduce the nontrivial factor \(n/d=3\)
in the label. With reference \(w_q=4^{n/q}\), the two root labels are
1 and 2 respectively, and the specialized residues of \(\beta_2\) are
172932 and 184846. Their Euler signs are \(+1,-1\).
The two odd depths survive the pushforward separately. They are not a
complex-conjugate pair (complex conjugation is trivial in this real cubic
field), not a low/high conductor collision, and not an even-Frobenius or
large-lift-defect sector. The other critical roots are all mod-\(p\) units.
Thus this above-degree paired column contributes \(-1\) to the required
Hilbert product while contributing an even rational valuation.

## Angular unit: actual rescue, and its exact limitations

At all other nonidentity \(n\)-th roots the product of the reduced
\(F_n\)-values is 47856. Therefore the actual normalized discriminant
unit is \(47856\cdot201986\cdot60269=174388\bmod p\) (the prefactor
\(n\) is square). Its quadratic character is \(-1\).
So the actual pair still gives a **local unit** witness of nonsquareness.
This example refutes parity-only selection but not unit-based rescue
in the signed sector. The older unsigned counterexamples in #181 need
not have the same nonzero dyadic contrast.

One cannot deduce angular rescue from the pair, the auxiliary labels, the
full mod-\(p\) critical polynomial, and the dyadic vector alone. Indeed
the controlled, **non-harmonic** perturbation \(F_n+8pc\) preserves
the derivative, the entire mod-\(p\) data, the cubic labels and ratio
characters, and the mod-8 data. Except at two excluded \(c\bmod p\),
it also preserves both depth-one valuations and hence the signed paired
column. It changes the normalized unit to
\[
 47856(201986+8c)(60269+8c)\pmod p.
\]
For distinct \(u,v\), the unweighted quadratic character sum of
\((u+t)(v+t)\) over \(t\in\mathbb F_p\) is \(-1\):
complete the square and count \(y^2=x^2-b^2\), \(b\ne0\), by choosing
\(x-y\ne0\) and putting \(x+y=b^2/(x-y)\). There are \(p-1\) such
pairs. Since 47856 is a nonsquare, the displayed perturbed unit is a
square for \((p-1)/2\) shifts and nonsquare for \((p-3)/2\) shifts,
with two vanishing shifts excluded. For instance, \(c=2\) gives
\(13234=91642^2\bmod p\). This is only an obstruction to
discarding the actual constant coefficient; no perturbed polynomial
is used as evidence about the original conjecture.

## Reproducibility and next step

The portable C++ replay is an exact mixed-radix DFT of all 106928
nonidentity critical values, with 29 direct Horner controls and both
mod-\(p^2\) stationary/lifted evaluations. The independent Python replay
uses exact polynomial gcd and complementary resultant via python-flint,
extended Euclid for the critical units, and integer Gaussian-period
multiplication tables with all dyadic reductions. It checks the signed
residues and the shift counts. No unsearched range is asserted free of
counterexamples.

Commands:
- g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/check_above_degree_signed_pair.cpp -o /tmp/q3-above-cert && /tmp/q3-above-cert
- python3 Yamamura/Research/check_above_degree_signed_pair.py  (python-flint installed)
- lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py

Lean checks stationary evaluation, binary modular powering correctness,
the exact sign and quartile arithmetic; the large numerical replays and
application of the #465 arithmetic bridge are not claims of a formal
discriminant endpoint. The next essential obligation is to exploit
the actual normalized complementary unit (or a simultaneous global
relation excluding cancellation), not to prove universal absence of
signed odd pairs even above degree. No new degree frontier is claimed.

## Lean verification status

`Yamamura.Research.AboveDegreeSignedPair` compiles under Lean 4.36 and is kernel-checked: stationary evaluation vanishing of first-order nilpotent displacement, fuel-bounded binary modular powering with a proved correctness theorem `modpow = a^e` in `ZMod m`, and the exact signed-pair Euler computation `172932^106929 · 184846^106929 = −1` in `ZMod 213859` — the opposite-sign certificate core. Registered as graph node `above-degree-signed-pair-input`. Exhaustive root product and cyclotomic place identification remain unformalized.
