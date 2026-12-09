# Retain quadratic CM mass for exactly two prime factors

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1)
([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7557326546)),
[#396](https://github.com/porarrirr/yamamura-conjecture/pull/396),
[#433](https://github.com/porarrirr/yamamura-conjecture/pull/433),
[#447](https://github.com/porarrirr/yamamura-conjecture/pull/447),
[#449](https://github.com/porarrirr/yamamura-conjecture/pull/449),
[#453](https://github.com/porarrirr/yamamura-conjecture/pull/453),
and [#458](https://github.com/porarrirr/yamamura-conjecture/pull/458).
Mathematical research, target/exploration.

**New uniform pointwise conclusion.** Let \(n=q^a r^b\) be an odd square
with distinct primes, \(q^a>r^b\). There is an actual integer \(U\) of
logarithmic mass at least \((8/225-o(1))n^2\), with no prime divisor
of \(n\), after removing both of the following sectors at *every depth*:
the primes whose unique Frobenius involution is complex conjugation,
and those whose unique involution flips only \(q\), the larger
prime-power component. If the discriminant is square, \(U\) must be
square. This supplies the exactly-two-prime-factor case of the
selective CM exclusion in #458. It does not conclude nonsquareness.

## 1. Retain the larger cyclotomic component

At a full conductor \(d=q^j r^\ell\mid n\), write \(D=q^j,E=r^\ell\)
and \(K=\mathbb Q(\zeta_d)\). Choose the CRT exponents \(e_D,e_E\) so
\(e_D=1\bmod D,\ e_D=0\bmod E,\ e_E=1-e_D\bmod d\), and put
\(\eta=\zeta_d^{e_D}\), \(\xi=\zeta_d^{e_E}\), both primitive in their
respective orders. Thus \(\zeta_d=\eta\xi\) and there is **no drifting
CRT inverse multiplier** in powers of \(\eta\).

Let \(s\) be the singleton flip of the \(E\) component, \(H=\{1,s\}\),
and \(M=K^H\), a CM field with conjugation \(c\). Write
\(A=LF_n(\zeta_d)\), \(L=\operatorname{lcm}(1,\dots,n)\),
\(B=N_{K/M}(A)=A\,sA\), and
\[
 J=(B)+(\bar B),\qquad
 V_d=\frac{|N_M(B)|}{N_M(J)}.
\]
Here \(V_d\) is the denominator ideal norm of \(B/\bar B\) and
\(|N_M(B)|\) is the actual raw norm \(R_d\). The local split pair and
inert-degree argument of #458 gives \(v_p(V_d)\equiv v_p(R_d)\bmod2\)
for \(p\nmid n\). In \(M/K^{\{1,s,c,sc\}}\) the relative quadratic
prime is inert if the unique Frobenius involution in \(K\) is \(c\)
or \(sc\) (the flip of only \(D\)). At these primes \(V_d\) has no
support. If the unique involution is \(s\), \(V_d\) may survive, but
its depths in \(M\) are even because \(N_{K/M}\) has relative
residue degree two. This distinction explains why the resulting
mass does not itself imply an odd rational valuation.

For \(n/2<p\le n\), \(p\nmid n\) and \(p^2>n\). Reducing the actual
normalized harmonic polynomial gives \(A\equiv (L/p)\zeta_d^p\).
Therefore, with unit \(C_p=(L/p)^2\),
\[
 B\equiv C_p\eta^{2p},\qquad
 \bar B\equiv C_p\eta^{-2p}\pmod p .
\]
The phase distinguishing their two blocks is \(t_p=4p\bmod D\), not
zero. This is precisely the point where the balanced Band-1 argument
in #458 cannot be applied.

## 2. Finite coefficient box in the retained power basis

Let \(\nu=\varphi(D)\) and \(1\le k\le\nu/2\). Put
\[
 w_p=\max(0,k-\min(t_p,D-t_p)),\qquad
 W=\prod_{n/2<p\le n}p^{w_p}.
\]
Assume there is one prime \(p_0\) in this window with
\(k\le t_{p_0}\le\nu-k\). Then the exact finite inequality is
\[
                  V_d\ \ge\
     \left(\frac{W^{1/(2k)}}{2k}\right)^{[M:\mathbb Q]}.           \tag{1}
\]
This transfer of #447 needs two changes: a norm-projected element
(instead of the original harmonic element) and coefficients in the
*retained* cyclotomic subfield, not all of \(M\).

Take two integer coefficient polynomials \(U,V\) in \(\eta\) of degree
less than \(k\). Modulo \(p\), the map to \(UB+V\bar B\) has image of
size at most \(p^{2k-w_p}\), because after removing a scalar unit
its two length-\(k\) monomial blocks start at 0 and \(t_p\) modulo
\(D\), with exactly \(w_p\) overlaps. At \(p_0\) they are disjoint
and lie in the power basis below \(\nu\). Those basis vectors remain
independent modulo \(p_0\) in \(O_M\), since
\(O_M\cap\mathbb Q(\eta)=\mathbb Z[\eta]\) makes the inclusion saturated
also modulo \(p_0\). Thus a nonzero integer pair of coefficient
vectors cannot map to zero: divide any purported relation by the
common \(p_0\)-power of its coefficients and reduce.

Use only the collision primes \(w_p>0\) in the CRT product \(m\).
If that set is empty (1) is immediate. The box
\(\{0,\dots,T\}^{2k}\), with \(T=\lfloor m/W^{1/(2k)}\rfloor\),
has more points than images modulo \(m O_M\). Subtraction yields
a nonzero \(UB+V\bar B\in mO_M\) with coefficient sizes at most \(T\).
Since all \(p\mid m\) are unit primes for \(B\), division by \(m\)
keeps the result \(\Delta=(UB+V\bar B)/m\) in \(J\). At every
archimedean embedding, \(|B|=|\bar B|\), so
\(|\Delta|\le 2kW^{-1/(2k)}|B|\). Norms yield (1).

## 3. Uniform prime phase, not an assumption about large-modulus APs

Write \(I=(n/2,n]\). Uniformly for odd \(D\mid n\) with
\(n^{5/12}\le D\le n\), the log-prime measure of \(4p/D\bmod1\),
\(p\in I\), divided by \(n/2\), tends to the uniform measure on
the unit circle. For every fixed interval its log mass is its
length times \(n/2+o(n)\); the discrepancy is uniform in intervals
by sandwiching them between a finite mesh of fixed intervals.

* If \(D\le n^{3/4}\), for each fixed nonzero integer frequency \(v\)
  reduce the denominator \(Q=D/\gcd(D,4v)\). The
  [Vaughan estimate, Montgomery–Vaughan II, Theorem 17.1](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf#page=79)
  at \(n\) and \(n/2\) bounds the \(\Lambda\)-weighted difference
  by \(O_v((nQ^{-1/2}+n^{4/5}+n^{1/2}Q^{1/2})(\log n)^{5/2})=o(n)\).
  Prime powers other than primes cost \(O(\sqrt n\log^2 n)\).
  The zero frequency uses the PNT. Fixed trigonometric approximants
  or the interval form of the Weyl criterion prove the assertion.
* If \(D>n^{3/4}\), the preimage of a fixed interval in phase consists
  of whole intervals of length its fraction of \(D/4\). There
  are exactly \(2n/D\) complete phase periods, since \(D\mid n\)
  and \(4I\) has endpoints \(2n,4n\). The
  [Huxley short-interval PNT](https://doi.org/10.1007/BF01418933)
  applies uniformly at these lengths (which exceed \(n^{2/3}\)
  for each fixed positive interval length). Summing the uniform
  relative error over the intervals proves the claim.

Fix \(0<\eta_0<1/4\) and \(k=\lfloor(1/2-\eta_0)\nu\rfloor\).
The disjoint phase interval has length \(2\eta_0\nu+O(1)\), with
\(\nu/D\ge2/3\); thus it contains an actual prime in \(I\).
The tent \(w_p/D\) as a function of phase \(x\) is
\(\max(0,k/D-\min(x,1-x))\). These functions are uniformly bounded
and Lipschitz, so the uniform interval discrepancy gives
\[
           \log W=(1+o(1))\frac{n k^2}{2D}
\]
because the tent integral is \((k/D)^2\) and \(k/D\) is bounded
away from zero. First keep \(\eta_0\) fixed, then take it arbitrarily
small in (1). Since \([M:\mathbb Q]=\varphi(d)/2\), this proves
uniformly in the stated range
\[
 \log V_d\ \ge\left(\frac{1-1/q}{16}-o(1)\right)n\varphi(d).      \tag{2}
\]
No GRH, distribution claim for an individual large-modulus residue,
or prime asymptotic on a varying input parameter is used.

## 4. Selectively remove the small component and both even sectors

Take \(Y=\tau(n)\log n=n^{o(1)}\); the total totient mass of
\(d\mid n\) with \(n/d\ge Y\) is at most \(n\tau(n)/Y=o(n)\).
At the remaining full conductors \(D\ge q^a/Y\ge n^{5/12}\)
eventually. Their total totient mass is
\[
       n(1-q^{-a})(1-r^{-b})-o(n).
\]
Strip the primes dividing \(n\) from (2) at these full factors;
the raw #396/#449 bound loses only \(O(n(\log n)^2)\).
All full conductors may be admitted, since others contribute
nonnegative log mass. At the non-full conductors containing \(q\)
(the pure \(q\)-powers), use the ordinary conjugate-unpaired norm.
At either excluded Frobenius pattern the order at \(q\) is even,
so these non-full factors also have no support. Put all factors
not containing \(q\) on the complementary side \(Z\) (raw norms
are enough). Their total log mass is \(O(n r^b)=O(n^{3/2})\).

Let \(X\) be the product of the admitted factors, all prime-to-\(n\),
and \(U=X/\gcd(X,Z)\). The Frobenius involution pattern is unchanged
at full conductors because 2-primary orders are determined modulo
\(q,r\). Thus both exclusions hold in \(U\) at every depth.
The parity identities give that a square discriminant forces
\(XZ\) square, hence \(U\) square. Finally
\[
 \log U\ge\log X-\log Z
  \ge\left(\frac{(1-1/q)(1-q^{-a})(1-r^{-b})}{16}-o(1)\right)n^2
  \ge (8/225-o(1))n^2.                                           \tag{3}
\]
For the constant, \(q\ge3\), and among two distinct odd primes
one is at least 5; \(a,b\) are even positive. Here the discarded
sector can be moved further to the near-top cut using #449, with
only \(o(n^2)\) loss and with both patterns still forbidden.
The #453/451 full-depth budget then applies to the retained
prime sizes. Support of \(U\) at odd Frobenius order or at the
remaining \(r\)-only pattern is still allowed. In particular
the exact square certificate (3) does not yet rule out
all-even depths at isolated split primes.

## 5. Common reduction over the whole odd-square problem

Combining (3) with previously proved cases yields a single pointwise
necessary condition at **every** sufficiently large odd square \(n\),
including the entire third dyadic quarter. Let \(q^a\) be its largest
prime-power component. There is a positive prime-to-\(n\) integer of
log mass at least \((8/225-o(1))n^2\) that would be square if
\(\operatorname{disc}(F_n)\) were square. It contains no prime
whose full-modulus Frobenius involution is either the all-components
flip or the \(q\)-only flip. If \(n\) is a prime power these two
conditions coincide.

* At a prime power, take the ordinary conjugate-unpaired norm
  and #449's near-top cut; the uniform lower bound
  \((1/8-o(1))n\varphi(n)\) is stronger than \(8/225\) on the
  \(n^2\) scale. Here all even Frobenius support is removed.
* With exactly two distinct primes, use (3).
* With at least three distinct primes, apply #458's selective
  three-block CM construction (one block the largest component),
  which gives the stronger constant \(1/\pi^2\).

This is a uniform reduction of the possible square mechanisms,
not a decomposition into already-solved degree families.
Even in the prime-power case, where all surviving residue degrees
are odd, a prime of odd residue degree may have even local depth.

## 6. Strengthened prime-size budget in the common reduction

There are explicit first-layer savings from the two simultaneous
Frobenius exclusions, even after the full-depth lift-defect cut
of #453. Let \(q^a\) again be the largest component and put
\[
 m_2=\begin{cases}
 0,&q \text{ is the only prime factor},\\
 v_2(r-1)-1,&q,r \text{ are the two prime factors},\\
 \max_{r\ne q,\ r\mid n}v_2(r-1),&\text{at least three prime factors},
 \end{cases}
 \qquad
 F=2^{(v_2(q-1)-m_2)_+}.
\]
Every prime \(p\) of the common retained block satisfies
\(v_2(\operatorname{ord}_q(p))\le m_2\). For two factors,
the surviving patterns have both local orders odd, or the 2-part
at \(r\) strictly greater than that at \(q\); the local order at a
pure \(q\)-power factor is odd. With at least three factors,
a strict maximum at \(q\) would be the forbidden singleton;
all admitted non-full conductors use the all-involution strip
with \(q\) present. For prime powers, all admitted factors have
odd Frobenius order. These exclusions depend on local orders,
not on any bound for their depths.

The exact CRT density factor \(\rho=\rho(n)\) can be smaller than
\(1/F\). Write \(\nu_i=v_2(q_i-1)\), \(S=\sum_i\nu_i\), with \(\nu=v_2(q-1)\) and
\(\mu=v_2(r-1)\) in the two-factor case. Among the
unit classes modulo the radical of \(n\), using the uniform 2-primary
cyclic groups, the allowed fraction is
\[
 \rho=\begin{cases}
 2^{-\nu},& q\text{ only},\\[1mm]
 2^{-\nu-\mu}\left(1+\displaystyle\sum_{j=1}^{\mu}
                     2^{j-1+\min(\nu,j-1)}\right),&q,r,\\[2mm]
 1-2^{-S}\left(\displaystyle\sum_{j=1}^{\min_i\nu_i}2^{(j-1)\omega(n)}
       +\displaystyle\sum_{j=1}^{\nu}
           2^{j-1+\sum_{r\ne q}\min(v_2(r-1),j-1)}\right),
       &\omega(n)\ge3.
 \end{cases}                                                     \tag{4}
\]
In the two-factor case the sum counts the strict inequality
at the \(r\)-side; the first term counts both odd. In the last
case the two subtracted sums count respectively all equal
positive 2-order exponents and a strict maximum at \(q\).
They are disjoint. Ordinal 2-part \(2^j\) with \(j>0\)
has \(2^{j-1}\) elements in a cyclic 2-primary group and
the trivial order has one. Thus this formula is exact.
In particular \(0<\rho\le1/F\); the all-odd tuple always
remains possible.

Move all factors with \(n/d\ge Y\) into the lower complement,
where \(Y\) is the #449 subpower cutoff. The mass bound is
unchanged up to \(o(n^2)\). In the low lift-defect sector
\(J\le T\) of #453, a supporting prime satisfies
\(p^\lambda\equiv1\pmod M\) for one \(M=d/J>n/(YT)\).
Replace \(M\) by \(M'=\operatorname{lcm}(M,\operatorname{rad}(n))\)
without leaving the set of divisors of \(n\) or weakening its
size bound. The relation \(p^\lambda\equiv1\bmod M'\) still
holds because \(\lambda\) is divisible by every \(q_i-1\).
Modulo \(q_i^{b_i}\parallel M'\) each admissible residue modulo
\(q_i\) has the same number
\(q_i^{\min(b_i-1,v_{q_i}(\lambda))}\) of lifts satisfying the
power equation. Therefore (4) is **exactly** the factor multiplying
the number of \(p^\lambda\equiv1\bmod M'\) classes. Adjoining
the radical is essential: without it a modulus missing a prime
of \(n\) would not encode its 2-order type.

Consequently the #453 bound for the first layers in this allowed
prime sector has its factor \(1/Q(n)\) replaced by \(\rho/Q(n)\).
Its full-depth estimate removes \(o(n\varphi(n))\) for the
remaining large lift defects. For any fixed \(0<\epsilon<1/3\),
the leading mass therefore still lies above the size cutoff
\(P=n^{4/3-\epsilon}Q(n)/\rho(n)\) or beyond the clipped depth
\(\lfloor n^{\epsilon/2}\rfloor\) below \(P\). For instance
\(1/\rho\le\prod_i2^{\nu_i}\le\operatorname{rad}(n)\), so the
logarithmic factor in the counting estimate is uniform. This
is an inequality about actual retained contribution, not parity.

Independently of the new filter, for an odd square
\[
 Q(n)\ge\max_{\ell^b\parallel n}\ell^{b-1}
             \ge n^{1/(2\omega(n))}.                            \tag{5}
\]
To see the first bound, let \(L\) be the largest *prime* divisor;
\(v_L(\lambda)=0\), so its factor contributes at least \(L\).
For any other \(\ell\), \(\ell^{v_\ell(\lambda)}<L\) because the
valuation of the lcm is a maximum over \(s-1\).
Multiplying the \(\ell\)-factor of \(Q(n)\) by the \(L\)-factor
therefore bounds \(\ell^{b-1}\) from below. The second inequality
uses even positive \(b\). For two primes (5) yields at least
\(n^{19/12-\epsilon}/\rho\) for the size cutoff, even when the radical
is \(\sqrt n\). For prime powers, the formula specializes to
\((1-1/q)n^{7/3-\epsilon}/\operatorname{oddpart}(q-1)\). Neither cutoff
guarantees oddness at the surviving deep or large primes.

## Independent checks and Lean boundary

    python3 Yamamura/Research/check_unbalanced_cm_phase.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The Python check compares the literal phase in actual cyclotomic
norms, rank of the shifted power basis, explicit short CRT-lattice
vectors, exact HNF common ideals and the finite bound (1). It also compares
independent complete-period interval pullbacks and the exact CRT
class counts (4), rather than testing the asymptotic analytic input.
Separate actual Q3 control \(n=83349^2=3^{10}7^6,d=21,p=13\)
has raw norm valuation 2 and projection valuation 0 from normalized
precision \(13^4\). This verifies a strict even-sector exclusion
but is not an odd witness or a new solved degree.
Lean scope: monic quotient disjoint-block injectivity, exponent
rotation, the two-prime constant and the lcm component compensation. No analytic or number-field
bridge is claimed kernel-checked. No Target, Result, proof graph,
route, workflow or verifier edits.

## Lean verification status

`Yamamura.Research.UnbalancedCMPhase` compiles under Lean 4.36 and is kernel-checked: monic power-basis quotient disjoint-shift block injectivity — the coefficient-box injectivity core, inverse-residue phase rotation to exponent `2j`, and totient-fraction mass constants ≥ 8/225. Registered as graph node `unbalanced-cm-phase-input`. Algebraic-number and analytic bridges remain unformalized.
