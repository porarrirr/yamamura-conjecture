# Even a first-visible higher dyadic mark does not decide the rational norm

The claim that a first-visible quartic, octic or higher dyadic mark
forces a **rational** nonsquare is false for general cyclotomic CM
norm inputs; the same obstruction is compatible with a square
rational norm. The following is a deformation argument, not a
counterexample involving the constant-one harmonic input.

Use the notation of the
[actual mark theorem](../strategies/dyadic-subfield-marks.md), in the
case 2 splits completely in \(E_r\) and the shift of 3 is the unique
involution. Fix any desired word of 1's and 5's that is constant
on each pair for \(\sigma\), the nontrivial element of
\(\mathrm{Gal}(E_r/E_{r-1})\); this can be the exact actual profile.
At one chosen place in each active pair choose a local unit norm
congruent to 5 mod 8, at the other places choose 1. This is possible
since \(K_1/E_r\) is unramified at 2, and the unit norm from a
finite unramified extension of local fields is surjective
(equivalently apply residue norms and then traces on successive
unit quotients). Use one prime above each dyadic place if it
splits. Choose \(B\in\mathcal O_{K_1}\) simultaneously realizing
these finite residue requirements by CRT, also \(B\equiv1\) at
the ramified prime above \(q\). Set
\(\theta=N_{K_1/E_r}(B)\), choose a lift
\(\tilde\sigma\in\mathrm{Gal}(K_1/\mathbb Q)\), and take
\[
 Z=\theta\,\sigma(\theta)
   =N_{K_1/E_r}(B\,\tilde\sigma(B)).
\]
This is itself a totally positive integral CM norm and a \(q\)-unit.
At 2 it has exactly the prescribed profile. But it belongs to
\(E_{r-1}\), so its norm down to \(E_{r-1}\) is \(Z^2\) and
its rational norm is \(N_{E_{r-1}/\mathbb Q}(Z)^2\).
A genuine nonsquare proof needs additional harmonic information
that prevents this kind of exponent pairing. The higher marks
still force actual odd valuations in individual slots; it is the
rational sum that can cancel.
