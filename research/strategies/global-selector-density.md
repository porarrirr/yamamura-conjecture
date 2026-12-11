# Global lower densities from three actual Q3 discriminant selectors

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7587699621)),
#202, #572, #573, #576, #577, #578. Mathematical exploration; no
Target, result or proof-graph change.

## Statement

For \(X=2^k,\ \alpha=3/2,\ \beta=7/4\), take the prime-root interval
\(Q_k=\{q\text{ prime}:\alpha X<q^2<\beta X\}\).
Let \(D_k(\gamma)\) be the fraction of these roots for which the
actual rational discriminant at \(n=q^2\) has a prime \(p>n^\gamma\)
of odd valuation. Empty blocks at finitely many small indices can
be ignored. The following lower bounds are unconditional:
\[
 \liminf_{K\to\infty}\frac{1}{K}\sum_{k=1}^K D_k(1/6)\ \ge 0.76,\qquad
 \liminf_{K\to\infty}\frac{1}{K}\sum_{k=1}^K D_k(1/5)\ \ge 0.12.
\]
With weights \((\log q)/q\) over all roots through block \(K\), the
corresponding lower bounds are 76% and 11%. The prime is distinct from
\(q\) and is a nonresidue modulo a detector in the relevant bank
(the fifth-root bound uses only \(7,11,23\)).
Separately, among **all odd-square degrees** (allowing composite
roots), the block-mean fraction with nonsquare discriminant is at
least 74%. These are averages over all Q3 dyadic blocks, not claims
about every block or ordinary densities.
The two thresholds use \(n\) itself, not the lower block endpoint.

## Actual selectors by band

Use \(L=\operatorname{lcm}(1,\ldots,n)\) and
\(T=\operatorname{Res}(S_{q^2},L F_n)\), where \(S_m=1+Z+\cdots+Z^{m-1}\).
The standard derivative formula for odd squares gives
\(\operatorname{disc}(F_n)=nT/L^{n-1}\), with square prefactor and
\(T>0\), as in #577. In the \(d\)-adic leading band
\(b=\lfloor n/d^e\rfloor\) with \(e\ge1\), reduce \(d^e F_n\)
modulo \(d\); it is \(\sum_{j=1}^b Z^{jd^e}/j\).
For \(d\ne q\), the Frobenius exponent permutes the nontrivial
\(q^2\)-th roots. The scalar changing the normalization to \(L\)
has even exponent. Thus the displayed signs below are signs
of \(T\) itself. All exceptional primes dividing fixed periods
are finite and discarded from the asymptotics.

At 7 use Bands 3 and 5 of [#572](https://github.com/porarrirr/yamamura-conjecture/pull/572).
The negative fractions among prime-root residue classes are **both
\(1/2\)** (periods 48 and 2400). Do not use the different density
\(77/150\) for all odd roots in Band 5. The independent replay uses
the quadratic and quartic geometric-series rings.

At 11 use the active bands of [#578](https://github.com/porarrirr/yamamura-conjecture/pull/578),
with pinned exact counts:
\[
\begin{array}{c|rrrrrr}
 b&2&3&6&7&8&9\\
 \rho_{11,b}&1/2&1/2&1/2&1/3&3802064/7613424&92736/186624\\
 M_{11,b}&5&5&80525&1330&9743585&885780
\end{array}
\]
All these periods and the two periods at 7 are coprime to 11.

At 23 use Band 2 only. Up to factors of square resultant the
harmonic leading polynomial is \(Z+2\), and \(-2\) has exact
order 22 modulo 23. The sign is therefore that of
\(1+(-2)+\cdots+(-2)^{q^2-1}\). Among the odd classes modulo
22 prime to 11, it is negative exactly when
\(q\bmod11\in\{2,3,4,7,8,9\}\), so the fraction is \(3/5\).
The coprimality of periods proves exact **prime-root residue**
independence of the 23 row from either the 7 or 11 row,
by the Chinese remainder theorem and the prime number theorem
in fixed progressions. No such independence is asserted for the
7 and 11 rows.

For each negative sign \((T/d)=-1\), the positive \(d\)-unit integer
\(T\) has a prime with odd valuation and \((p/d)=-1\). Its valuation
has the same parity in the rational discriminant. Also \(q^2 F_n\)
at the degree prime reduces to \(Z^{q^2}\), a unit at the root
of the reduced \(S_{q^2}=(Z-1)^{q^2-1}\); thus \(v_q(T)=0\).

## Frequencies without logarithmic independence

Set \(a_d=\log_d 2\) and \(I_{d,b}=[\log_d b,\log_d(b+1))\) on the
circle; its length is \(\lambda_{d,b}=\log_d((b+1)/b)\).
For a fixed normalized root \(z=q/\sqrt X\) in
\((\sqrt\alpha,\sqrt\beta)\), band membership is
\(ka_d+\log_d(z^2)\bmod1\in I_{d,b}\).
Each single rotation is irrational by prime factorization, so
its Cesàro band frequency is \(\lambda_{d,b}\).

We do **not** assume joint rational independence of the logarithms.
Set \(M=131072\). The exact rational replay proves, separately
for all three pairs \(d,d'\), that
\[
 h a_d+j a_{d'}\notin\mathbb Z
 \quad(0<\max(|h|,|j|)<M).
\]
For nonzero \(h,j\), use scaled approximants \(A_d/10^{30}\) within
\(10^{-30}\) and compare every positive \(h<M\) against every signed
nonzero \(j\) with \(|j|<M\). The comparison is exhaustive: sorting
the second circle residues makes the two neighboring points (including
wraparound) the nearest alternatives. Negating the relation handles
negative \(h\). A single zero coefficient is covered by irrationality.
The log enclosures use a rational atanh partial sum and positive tail
bound after arguments are scaled into \([1,2]\). Minimum separations
are compared to \(2(M-1)\) in the scaled integers; no floating point
comparison is used.

Here is a direct rectangle bound, included to avoid relying on a
discrepancy theorem or hidden constants. On the unit circle the
nonnegative Fejér kernel
\(F_M(u)=M^{-1}|\sum_{h=0}^{M-1}\exp(2\pi ihu)|^2\)
has integral 1, frequencies of magnitude \(<M\), and
\(F_M(u)\le\min(M,1/(4Mu^2))\) for \(0<|u|\le1/2\).
The bound follows from the geometric sum and
\(|\sin(\pi u)|\ge2|u|\). For an arc \(I\), set
\(P_I=1_I*F_M\). Then \(0\le P_I\le1\), and shifting the two
endpoints of the arc gives
\[
 \|P_I-1_I\|_1\le\int 2|u|F_M(u)\,du
 \le E_M=\frac{1/2+\log M}{M}.
\]
At any two phase shifts the mean of the product of the smoothed arcs
is exactly the product of lengths: in the finite Fourier expansion
only the constant frequencies survive by the certificate above and
the finite geometric-sum limit. Single irrational rotation
equidistribution bounds the mean errors of the two indicator
factors by their respective \(L^1\) errors. Therefore the limsup
rectangle frequency is at most \(|I||J|+2E_M\), uniformly in
the bound for all choices of phase shift. This argument does not
require the rectangle frequency to have a limit.

To apply this to prime roots in a block, subdivide the normalized
root interval at the finitely many band boundaries for 7, 11
and 23. The fixed-progressions prime number theorem supplies the
residue-class prime fractions on each piece with error \(o(1)\)
in the normalized total, uniformly in endpoints. This follows by
subtracting the two fixed-progressions counting functions throughout
the same compact scale interval, and there are boundedly many pieces.
The main weighting on normalized roots is \(dz/(\sqrt\beta-\sqrt\alpha)\).
For the weighted version \((\log q)/q\), partial summation gives
\(dz/(z\log(\sqrt\beta/\sqrt\alpha))\) with the same uniform convergence,
and the total prime mass per block tends to
\(\log(\sqrt\beta/\sqrt\alpha)\). Integrating the shifted rotation
estimates with either probability measure is justified by dominated
convergence for single bands and bounded reverse Fatou for limsup
pairs. Standard fixed-modulus PNT input:
[Davenport, Multiplicative Number Theory](https://w3.impa.br/~goncalves/NotesDavenport.pdf#page=39).

For the 7/11 pair, the residue overlap in a rectangle is bounded
by the minimum of the two fractions, since reduction from the
combined fixed modulus is uniform onto either set of reduced
classes. For the two pairs involving 23, it is the product by
the coprimality already checked. Add the single-selector means,
then subtract the pair-upper estimates (the pointwise first
Bonferroni lower bound). The replay proves a global average
selector lower bound strictly above \(0.35199\).
It uses only pair frequency exclusion, not a three-way one.
The selectors can point to the **same** odd prime.

## A larger fixed bank gives pointwise nonsquareness on most odd roots in the average

Add the first 150 primes \(d=2r+1\), with prime \(r\ge11\) coprime
to all the existing 7 and 11 periods, for which the following
Band-2 count is nonzero. This includes 23 and ends at 14207 in the
exact replay. There is no use of any conjecture about the infinitude
of such primes. In Band 2 the geometric factor has ratio \(-2\) and
period dividing \(2r\); its value on a square of an odd root depends
only on the root modulo \(r\). Among the \(r-1\) nonzero classes
the replay counts \(N_d\) negative classes using Euler's criterion.
Trial division verifies both primalities for this finite bank.
The mathematical consequences apply to arbitrarily large degrees.

The new root moduli \(r\) are pairwise coprime and also coprime
to the 7 and 11 periods. Consequently all pair overlaps in root
residues, except possibly the pair 7/11, factor exactly for prime
roots (no prime divides the finitely many periods eventually).
All pair phase estimates extend to the new bank using one sorted
certificate: fold every circle residue of \(hA_d/10^{30}\),
\(1\le h<M\), to its distance from zero. For two such residues
the minimum over sign choices of their circular separation is
exactly the distance between the folded points. The least distance
between differently labeled points occurs between two adjacent
differently labeled points in the sorted list: any intermediate
point yields a no-longer distance between different labels. The checker uses
integer arithmetic only, with two small nonzero and one degenerate
comparison against a brute-force reference. Exact equality is not
inferred from any decimal logarithm.

Let \(J\) be the previous 7/11 pair upper bound, including its
phase error, and let \(W\) be the sum of all the selected class
fractions (summing even different bands at the same detector).
Write \(\mu\) for the sum of the single-detector mean frequencies.
For \(N\) the number of negative selectors on a root, the upper
second moment is at most
\[
 \mu+\mu^2+2J+2E_MW^2.
\]
Indeed \(N\) counts each detector at most once. For each other
pair of detectors the band-rectangle product contributes the
product of their single means plus at most the corresponding
\(2E_M\) times the product of summed class fractions. Dropping
subtractions of diagonals and allowing an extra contribution for
7/11 only weakens the bound. Use the pointwise inequality
\[
 1_{\{N>0\}}\ \ge\ 2aN-a^2N^2,\qquad a=0.18 .
\]
The exact replay gives \(\mu>4.223\) and upper second moment
\(<23.35\). The resulting global selector lower bound is strictly
above 0.76 for prime roots. The universal sixth-root budget below
then gives the actual prime-witness bound. For the fifth-root
claim retain just the three-prime bank; subtracting losses for
the entire larger bank would not justify that claim.

For **all odd roots** \(s\), use \(n=s^2\) and the full integer
resultant \(\operatorname{Res}(S_n,L F_n)\), whether or not \(s\)
is prime. At each detector additionally demand \(d\nmid s\),
so that the same tame leading calculation and rational
square-class transfer apply. For a period \(m\), among odd roots
the number of classes available is \(m/2\) if \(m\) is even and
\(m\) otherwise. The raw negative counts of 7 and 11 are the same
counts of reduced classes as before; we simply ignore every
nonreduced root class, even if it has negative sign. For the
additional Band-2 detectors the raw density is \(N_d/r\).
Each single actual density is the raw density times \(1-1/d\),
because the period is coprime to \(d\). For upper pair bounds
we may ignore both restrictions that the detectors do not divide
\(s\); then all coprimality products for pairs are still valid
with **raw** class fractions, and 7/11 again uses the minimum.
In the moment bound replace \(\mu^2\) by the square of the sum of
**raw** means, \(W\) by the sum of raw fractions, and use the
actual mean for the linear term and the pointwise inequality.
Uniform counting on fixed odd residue classes replaces the
prime number theorem. The replay gives actual mean \(>4.0636\)
and upper second moment \(<22.068\), so the global average
nonsquareness fraction for odd-square degrees is at least 74%.
The same lower bound holds restricting to composite roots, since
the prime-root fraction of all odd roots tends to zero uniformly
within the large blocks by the ordinary prime number theorem.
No lower bound on the size of its odd-valuation prime is proved
for composite roots: the polynomial budget counts distinct
prime degree roots and does not extend just by this averaging.

## Turning signs into witnesses at the stated sizes

The #577 budget argument is used with the cutoff depending on
the *particular degree*. If \(p\le n^\gamma\) is an odd row,
\(p\ne q\), some primitive \(q^j\)-root zeros the leading harmonic
polynomial at \(p\) and its residue degree is odd. In fact if
\(v_p(T)\) is odd, one norm layer has odd valuation and its
unramified residue degree \(\operatorname{ord}_{q^j}(p)\) must be
odd. After removing the monomial, the leading polynomial has
degree \(b-1\). So \(q\mid\Phi_h(p)\) for
\(h=\operatorname{ord}_q(p)\) odd, \(h\le b-1\).
When bounding a set of such pairs we need charge only the indices
allowed by that set of pairs, not degrees in the block which
violate their individual cutoff.

For \(p\le n^{1/6}\), split at \(C=(\beta X)^{1/7}\).
Below \(C\), charging all odd \(h\le p-2\) over all primes costs
\(O(C^3)\) in logarithmic budget. Above \(C\), one has \(p^7>n\)
and \(p^6\le n\), hence \(b\le\beta X/p^6\). The tail costs
\(O(X^2\sum_{p>C}p^{-12}\log(p+1))=O(X^{3/7})\).
Thus in every large block the adverse root fraction is
\(O(X^{-1/14})\) (root logarithmic mass is
\(\delta\sqrt X+o(\sqrt X)\) with
\(\delta=\sqrt\beta-\sqrt\alpha\)).
No detector condition was used for this exclusion; at 2 the
harmonic band is monomial and gives no adverse row.
It removes \(o(1)\) from the global selector bound.

For \(p\le n^{1/5}\) and \((p/d)=-1\) split at
\(B_6=(\alpha X)^{1/6}\). The lower part costs \(O(X^{3/7})\)
as above. For \(B_6<p\le n^{1/5}\) the individual pair cutoff
guarantees \(b\le\beta X/p^5\) **even if** some smaller degree
in the same block would already be in the next shell. Thus use
exactly the tail estimate from #577 and extend its majorant to infinity:
\[
 \log U_d\le \left(\frac{\beta^2}{9\pi^2\alpha^{3/2}}+o(1)\right)
 \sqrt X.
\]
For completeness, sum \(\log\Phi_h(p)\le\varphi(h)\log(p+1)\) over
the allowed odd \(h\), use
\(\sum_{h\le z,\ h\text{ odd}}\varphi(h)=2z^2/\pi^2+O(z\log(2z))\),
and use
\(\sum_{p>B_6,(p/d)=-1}p^{-10}\log(p+1)\sim B_6^{-9}/18\) by
partial summation and the fixed-modulus PNT. The totient error is
\(O(X^{1/3}\log X)\).
Distinct adverse \(q\)'s divide this one integer, so their
unweighted proportion is at most
\(c+o(1)\), \(c=\beta^2/(9\pi^2\alpha^{3/2}\delta)<0.19125\).
For \((\log q)/q\) weighting, using only the same root mass budget
gives at most \(c_w+o(1)\) with
\[
 c_w=\frac{\beta^2}
 {9\pi^2\alpha^{3/2}\sqrt\alpha\log(\sqrt\beta/\sqrt\alpha)}.
\]
In particular \(c_w<0.19881\) by the rational replay; it is slightly
larger than the unweighted coefficient.

Subtract this adverse cost only in blocks where the corresponding
detector has an active band at some point of the Q3 interval.
The respective upper densities of these block sets are exactly
\(\log_7(98/45),\log_{11}(245/54),\log_{23}(7/4)\).
Indeed each group of adjacent active bands \([b,c)\) overlaps
the block when \(X/d^e\in(b/\beta,c/\alpha)\);
the listed intervals are pairwise disjoint within each prime,
and the single rotation yields their lengths. Their sum is
\(<1.20912\). Therefore the unweighted block mean has a
fifth-root witness lower bound strictly above \(0.12\).
No positivity comes solely from a search cutoff: the projected
sign first guarantees an actual odd prime.

For the weighted variant, \(0.35199-c_w(1.20912)>0.11\), giving
the stated weighted fifth-root bound. The methods cannot guarantee every
block (cf. #573), and the crude unfiltered budget is not sufficient
once the cutoff permits the adverse pair itself across the next
power shell (cf. the failure note in #577).

## Reproduction and verification

Run c++ -std=c++17 -O3 Yamamura/Research/check_global_selector_resonance.cpp
-o /tmp/yama-resonance, then python3 Yamamura/Research/check_global_selector_density.py
--resonance-binary /tmp/yama-resonance. The Python-only command
(without this option) replays the independent small-bank result.
The high-band 11 counts are replayed separately by compiling
Yamamura/Research/check_eleven_prime_square_sector.cpp from PR #578,
pinned at a6b31ea512c8105b6100573074f5b644d270b2db. For example, fetch
refs/pull/578/head, check that hash, then use git show at that hash to
extract the source and compile it with c++ -std=c++17 -O3.
The independent septimal mod-7 counts also use the polynomial
data of #572 at 7c7cf349b709129aabda2c883dcb4a45999af920.
Nine independent full-polynomial finite-field resultant controls
include composite degrees 441 and 3249.
The Lean module checks the exact new Band-2/23 sign, finite
interval error implication, pairwise inclusion-exclusion, and
rational margins. The finite rational resonance scan, Fejér
and prime number theorem arguments, and conductor/valuation
assembly are not claimed as Lean endpoints.

Verified on Lean/Mathlib 4.36.0: eight repository tests, ordinary
verifier (4,210 jobs), research and Target kernel replays, and
import/axiom audit; seven direct and 2,945 transitive research
imports. Python 3.12.16 with GCC 14.2 C++17: full replay about
5.72 s, Python peak 46,340 KiB and C++ peak 312,832 KiB; it
sorted 152*(131072-1) folded points and certified minimum
scaled gap 319043316682811 > 262142. The C++ eleven-band count
was independently replayed from the pinned source. No natural
density, effective cutoff in the dyadic index, or proof of
the fixed theorem is claimed.

## Lean verification status

`Yamamura.Research.GlobalSelectorDensity` compiles under Lean 4.36 and is kernel-checked: the exact Band-2 residue class criterion modulo 23, the resonance enclosure implication, moment and inclusion-exclusion inequalities, and the rational density margins behind the global majority bounds. Registered as graph node `global-selector-density-input`. The norm lift, Fourier and analytic distribution arguments remain unformalized.
