# A simultaneous-conjugation anti-trace for composite square degrees

Exploration for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7657973633).
This extends the single quadratic anti-trace in #839 beyond pure
prime-power degrees. No target, result, graph, or verifier changes.
The obstruction from locally square collisions is eliminated from
the new signs, but a nonzero sign has not been forced at every
degree.

## Cover all packets by quadratic subfields, then use one norm

Let \(n=s^2>1\) be an odd square in strict Q3. Write the distinct
prime divisors of \(s\) as \(r_1,\ldots,r_\ell\), put
\(d_i=(-1)^{(r_i-1)/2}r_i\), \(t_i=\sqrt{d_i}\), and
\(E_i=\mathbb Q(t_i)\). Let \(A=\operatorname{lcm}(1,\ldots,n)F_n\)
and let \(M\) be the largest dyadic power at most \(n\).
Give each nonidentity conductor \(d\mid n\) to **one** index \(i\)
such that \(r_i\mid d\). The quadratic Gauss sum embeds \(E_i\)
in \(\mathbb Q(\zeta_d)\), with the compatible choices
\(\zeta_d^{d/r_i}=\zeta_{r_i}\). Define
\[
 B_i=\prod_{d\ \mathrm{assigned\ to}\ i}
     N_{\mathbb Q(\zeta_d)/E_i}\bigl(\zeta_d^{-M} A(\zeta_d)\bigr).
\]
The torsion monomial has norm one down to \(\mathbb Q\), so
\[
 D=\prod_i N_{E_i/\mathbb Q}(B_i)
   =\operatorname{Res}((X^n-1)/(X-1),A)>0
\]
has the full discriminant squareclass. The order-\(d\) factor of
this resultant will be denoted \(D_d\).

The \(d_i\) are independent rational squareclasses because they
have distinct odd prime supports. Let \(F\) be the multiquadratic
compositum, let \(\sigma\) flip all the \(t_i\), and put
\(K=F^{\langle\sigma\rangle}\). For \(B=\prod_i B_i\) one has
\(N_{F/K}(B)=D\) exactly, even though different packets live in
different quadratic subfields. Let
\[
 R=t_1(B-\sigma B)\in K,\qquad S=N_{K/\mathbb Q}(R).
\]
The global rational sign \(\rho_p=(D,S)_p\) is defined if \(R\ne0\).

**The degenerate case has mathematical content.** If \(R=0\), the
product of ratios \(B_i/\overline B_i\) is one. Applying the
automorphism changing only the \(i\)-th sign shows that each ratio
squares to one. The ratio cannot be \(-1\): if \(E_i\) is real,
both conjugates of \(B_i\) are strictly positive since complex
inversion fixes \(E_i\) and all the factors pair with conjugates.
If \(E_i\) is imaginary, the normalized harmonic monomial gives
\[
 \zeta^{-M}A(\zeta)\equiv a+2a(\zeta^{-M/2}+\zeta^{M/2})\pmod4,
 \qquad a=\operatorname{lcm}(1,\ldots,n)/M\text{ odd}.
\]
Indeed only the denominators \(M,M/2,3M/2\) contribute modulo four
in strict Q3. This reduction is inversion-invariant, and so is
its relative norm. The packet norms are units over 2 (the
mod-two harmonic is a monomial). Thus \(\overline B_i\equiv
B_i\bmod4\) is incompatible with \(\overline B_i=-B_i\).
The torsion normalization matters here, notably for \(r_i=3\).
Every \(B_i\) is therefore rational and \(D\) is a rational square.
In particular at any genuinely nonsquare degree every normalized
assignment gives a nonzero probe. The converse is not asserted.

## Support theorem and the singleton boundary

By the Hilbert projection formula,
\(\rho_p=\prod_{w\mid p}(D,R)_w\) over the places of \(K\);
rational reciprocity gives \(\prod_p\rho_p=+1\). A rational square
at \(p\) gives \(\rho_p=+1\) without any hypotheses on its contacts.

At an odd \(p\nmid s\) without a stationary torsion root, all
\(B_i\) are local units and all the extensions in question are
unramified. If \(R\) is a unit at \(w\), its Hilbert symbol with
the unit \(D\) is trivial. Otherwise, reduction gives
\(B=\sigma B\) because \(t_1\) is a unit. In the inert quadratic
residue field this implies \(B\) reduces to a base element;
in the split case the two reductions are equal. In either case
the residue norm \(D\) is square in the base residue field, so
the local symbol is again trivial. The descended rational
probe therefore has support only at **actual stationary primes**
and the finitely many places dividing \(2s\) or infinity.
At 2 in strict Q3, \(D\equiv1\bmod8\) (#833's monomial trace
calculation), and at infinity it is positive. At odd degree
primes one can evaluate the rational form \((D,S)_p\), without
assuming their corrections vanish.

## Exact split transfer and the higher-rank collapse

At any place \(w\) of \(K\) where \(F/K\) is split, specialize
to either embedding of \(F\) in \(K_w\). There
\(\sigma B=D/B\), so
\[
 R=t_1(B-D/B)
   =\frac{t_1}{B}(B^2-D).
\]
The last factor is a quadratic norm from \(K_w(\sqrt D)\).
Consequently \((D,R)_w=(D,t_1 B)_w\), without requiring a unique
contact or unequal depths. If a rational place \(p\) splits in
some \(E_i\), choose the embeddings with the \(i\)-th sign positive;
this is stable under the local Galois action and gives one from
each simultaneous-conjugation pair. Put \(h=2^{\ell-1}\) and
\(D_j=N_{E_j/\mathbb Q}B_j\). The product of the selected \(B\)'s
is \(B_{i,+}^{h}\prod_{j\ne i}D_j^{h/2}\). The selected product
of the \(t_1\)'s is \(d_1^{h/2}\) for \(i=1\) and
\((-d_1)^{h/2}\) for \(i\ne1\). For \(\ell\ge3\) all these
factors are squares, so the rational probe is trivial at any
place having a split \(E_i\). This includes tied valuations.

If \(p\) is odd, unramified in \(F\), and no \(E_i\) splits, all
are inert and Frobenius is exactly \(\sigma\). All \(h\) places of
\(K\) over \(p\) are rational unramified, with \(F/K\) inert.
The valuation of \(B\) is then the same at every place. If \(D\)
is nonsquare locally, its valuation is even (it is a norm
from the unramified quadratic) and its normalized unit is a
nonresidue. In that case after dividing out the common valuation
of \(B\), its residue cannot equal its conjugate, because its
norm would then be square. Hence every \(R\) has the same
valuation, and all \(h\) local bits are equal, giving zero sum
for \(\ell\ge2\). If \(D\) is square the sum is already zero.

At an odd ramified rational prime \(p=r_i\), exactly one \(E_i\)
ramifies. If any other \(E_j\) splits, the split formula applies.
Otherwise the local compositum is the product of the ramified
quadratic and the unramified quadratic. Inertia toggles \(i\)
and Frobenius toggles all the other factors, so the decomposition
group contains \(\sigma\), but inertia does not. Thus \(F/K\)
is unramified quadratic at each of \(2^{\ell-2}\) places of \(K\);
the local \(K_w/\mathbb Q_p\) is ramified quadratic. Again the
depths of \(B\) and \(t_1\) are the same at every such place,
and if \(D\) is nonsquare in \(K_w\) its angular unit is
nonsquare and fixes the depth of \(R\). These equal bits sum
to zero when \(\ell\ge3\). Together with 2 and infinity this
proves the exact limitation: **the full rational diagonal
anti-trace is identically trivial at every place when there
are three or more distinct prime divisors.** In particular
this is not a way to rule out an actual sparse collision in
higher rank.

## Exact two-pool filter and its singleton response

For two quadratic fields write \(B_1=a+b t_1\), \(B_2=c+e t_2\).
Then
\[
 S=4d_1(d_1 b^2c^2-d_2a^2e^2)
   =4d_1(a^2N(B_2)-c^2N(B_1)).
\]
At every place which splits in \(E_1\) the rational bit is
\((D,D_2)_p\), where \(D_2=N(B_2)\). At a place splitting in
\(E_2\) it is \((D,-d_1D_1)_p\), with \(D_1=N(B_1)\).
If both split the expressions agree by \((D,-D)_p=1\).
If both are inert the bit is trivial. This makes the norm
formula a Frobenius-filtered packet pairing at **every**
odd unramified place, not only the singletons. The finite
degree-prime correction is equally explicit: if one \(E_i\)
ramifies and the other is inert, use the ramified quadratic
\(K_w\), which has one place. If \(D\) is nonsquare in \(K_w\)
its valuation there is even and its normalized unit is a
nonresidue. With \(v_{E_i}\) giving the ramified uniformizer
value one, the local bit is then
\(v_{E_i}(B_i)+\mathbf1_{i=1}\pmod2\). If \(D\) is square
there, the bit is zero. The rational formula for \(S\)
also evaluates these cases directly.

At a tame singleton the active pool's field splits (the
unique geometric stationary root is rational), and among
the active pool's two branches exactly one is a nonunit.
Either split formula gives zero if the full valuation is
even, and for odd valuation reduces to the following unit
character. The singleton squareclass of \(S\bmod p\) is the opposite-pool
rational norm, times \(1\) if \(i_0=1\) and \(-d_1\) if \(i_0=2\).
In the first case the factor \(d_1\) has been discarded since the
active field splits. Thus a negative sign at a singleton is an
**odd full valuation**, with the explicit opposite-pool
quadratic character. More generally at odd valuation the bits,
indexed by assignments \(k_d\in\mathbb F_2\), have the affine
formula
\[
 (D,S_k)_p \ \text{as a bit}
 =\sum_{d\ne d_0}\operatorname{bit}_p(D_d)(k_d+k_{d_0})
   +\operatorname{bit}_p(-d_1)k_{d_0}.
\]
At even valuation the bit is zero. In particular second finite
differences in two packet assignment switches give a different
probe supported only on true non-singleton nonsquares (and
possibly degree primes). Conjugating an entire packet pool is
not a new rational probe for \(\ell\ge2\): this just conjugates
\(R\) up to a sign, whose norm to \(\mathbb Q\) is unchanged.

## Exact unfactored check at \(n=441\)

Take \(E_1=\mathbb Q(\sqrt{-3})\), \(E_2=\mathbb Q(\sqrt{-7})\),
\(K=\mathbb Q(\sqrt{21})\). The four mixed conductors
21,63,147,441 can each go to either pool. Each exact relative
norm is computed by a tower of coset norms in
\(\mathbb Z[X]/\Phi_d\), independently checking its rational norm
against an integer resultant. All sixteen assignments recover
the same 279393-bit \(D\); at 3 and 7 all signs are trivial.

For the singleton conclusion, also compute the exact reduced
denominator of \(\operatorname{Tr}(A^{-1})\) in the full product
critical algebra by rational polynomial inversion in each
conductor. This denominator is exactly \(D\). Indeed, with
\(W(Y)=\operatorname{Res}((X^n-1)/(X-1),A+Y)\), the trace is
\(W'(0)/D\), so this exact arithmetic says \(\gcd(W(0),W'(0))=1\).
At a tame prime dividing \(D\), two geometric contacts would
make both entries vanish mod \(p\). Thus **all** good divisors
are singletons at this degree. This independently cross-checks
the singleton conclusion of the exact control in #486 using the
complex-pencil denominator, not a new degree proof.

A batched exact prime-product gcd census checks 5,761,454 odd
primes through \(10^8\), with support precisely
43,103,127,491,883,434827,761671,2328691, all of depth one.
These identified values are not claimed new. The residual over
the sixteen assignments, in increasing binary order with
mixed conductors 21,63,147,441 as successively higher bits, is
\`0101101010100101\`. In particular the signed tail for the
assignment moving only conductor 21 to the second pool is
negative: some odd rational valuation at \(p>10^8\) has
the indicated nonresidue in the opposite-pool singleton test.
The difference from the all-first assignment is itself nonzero,
so a high witness also has a nonzero response to this individual
assignment switch. These two existential primes need not differ.
This is a signed support certificate, not a claim of identification
or distinctness from the unidentified witnesses in #587 or #821.
The checker compares every singleton bit to the affine formula.

Replay with Python 3.12.16, FLINT 0.9.0 and SymPy 1.14.0:

    python3 Yamamura/Research/check_composite_diagonal_antitrace.py --cutoff 100000000
    python3 scripts/verify.py

Lean verifies the binary algebra, the affine singleton formula
and even-power and sign identities. The Hilbert/corestriction
and cyclotomic assembly are written mathematics. **First
unresolved:** make one of these actual signed residuals nonzero
at each prescribed two-prime strict-Q3 odd square. The higher
diagonal construction cancels identically, so more-prime
degrees need a different, not fully corestricted probe.
A zero signed tail does not imply squareness.
