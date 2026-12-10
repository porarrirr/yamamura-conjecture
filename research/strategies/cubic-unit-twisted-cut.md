# Unit-twisted cubic reciprocity cuts and an off-diagonal above-degree residual

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7572385565)), [#465](https://github.com/porarrirr/yamamura-conjecture/pull/465), [#467](https://github.com/porarrirr/yamamura-conjecture/pull/467), [#469](https://github.com/porarrirr/yamamura-conjecture/pull/469), [#471](https://github.com/porarrirr/yamamura-conjecture/pull/471). Exploration, no claim of a Yamamura counterexample. The new signed cut changes the actual set of detectable completely split primes without changing any dyadic contrast. It gives a second, independent global balance equation; the explicit example forces more above-degree odd ideal support than the old signed column alone.

## 1. Two independent planes

Work with the actual positive element \(T\) of #465 in the real cyclic cubic field \(E\) of prime conductor \(q\mid n\), split at 2, with nonzero dyadic vector \(\tau\) and a generator \((\gamma)=\mathfrak l^a\) for odd \(a\) at one of the dyadic primes. Let \(\sigma\) be a generator, \(\gamma_j=\sigma^j\gamma\), and \(\beta_j=\gamma_j/\gamma_{j+1}\). For a global unit \(u\), write \(u_j=\sigma^j u\), \(\epsilon_j=u_j/u_{j+1}\). At a rational odd \(p\) split in \(E\), let
\[
 A_{p,j}=\sum_{P\mid p} v_P(T)\left[\frac{\beta_j}{P}=-1\right],\qquad
 B_{p,j}=\sum_{P\mid p} v_P(T)\left[\frac{\epsilon_j}{P}=-1\right]
 \quad\text{in }\mathbb F_2.
\]
The notation inside the brackets is the residue quadratic character. For all nonsplit rational odd primes the contributions vanish: the ratios are between conjugates at the unique place and their residue characters coincide there. At the real places \(T>0\). At each dyadic place \(T\) has class 1 or 5, and the unramified character of either class is trivial on units. Twisting \(\gamma\) by \(u\) therefore changes no dyadic coefficient. Hilbert reciprocity now gives the three simultaneous equations in each lane
\[
 \sum_{p>2} A_p=(\tau_j+\tau_{j+1})_{j=0}^2,\qquad
 \sum_{p>2} B_p=0.
\]
Both lane vectors are even because each three-conjugate product is 1. The twisted generator \(\gamma u\) gives \(A_p+B_p\); in particular if the residual sums of \(A\) and \(B\) outside a screened set differ, a prime outside that set is forced in the off-diagonal lane \(A_p\ne B_p\). This is a statement about actual valuations, not about the density of a prime pool.

The freedom is unconditional given the cubic-field hypotheses. By the Dirichlet unit theorem, the kernel of norm on \(\mathcal O_E^\times/\mathcal O_E^{\times2}\) has dimension two (norm is onto \(\{\pm1\}\) because \(E\) has odd degree). A unit square in \(E\) is already a square of a unit, by its finite valuations. The cyclic group of order 3 has no invariant nonzero element in this kernel: on an invariant class \([u]\) the product of the three conjugates is \([u]^3=[u]\), but in the kernel it is trivial. Thus any nonzero class in this plane, or any unit whose \(u/\sigma u\) is nonsquare, generates the two-dimensional plane by conjugation. The two-dimensional span of \(\beta_j\) has injective dyadic valuation-parity map, so intersects the unit plane only at zero.

This also gives an exact candidate-prime bound, not a selection theorem. Let \(M/E\) be the compositum of the two Kummer planes. Then \(\operatorname{Gal}(M/E)=\mathbb F_2^4\); \(M/\mathbb Q\) is Galois, the \(C_3\) action on both planes and their character duals is fixed-point-free, and commutators with a lift of a generator exhaust \(\operatorname{Gal}(M/E)\). Thus \(E\) is the maximal abelian subfield, and \(M\cap\mathbb Q(\zeta_n)=E\). At an odd \(p\) completely split in \(K_n\), the two restriction vectors consequently range independently over four possibilities each in Chebotarev's count. For a nonzero even column, dotting with a nonzero residue sign plane produces an even nonzero triple of marks: the dot product at all three shifts is zero only for the zero plane. Similarly the nonzero dyadic contrast has weight two, so these supports intersect. Thus at least one of the original and twisted choices of ratio detects *any given* nonzero even column at \(15/16\) of the fully cyclotomic-split primes, versus \(3/4\) without the twist. Equivalently, only the completely trivial joint Kummer signature is invisible there. These fractions are conditional on cyclotomic splitting and concern available marks **if** an actual nonzero even column is present. They make no distribution assertion for actual supports or their angular units. For the standard ingredients, see [Milne, Class Field Theory](https://www.jmilne.org/math/CourseNotes/CFT.pdf) (local norm symbols and global reciprocity, and the Frobenius/Chebotarev conventions).

## 2. Exact off-diagonal residual in an actual hard-quarter degree

Take \(n=327^2=106929\), \(q=109\), and the cubic periods \(\eta_j\) labelled by the powers of 6 in \((\mathbb Z/q)^\times/((\mathbb Z/q)^\times)^3\). Use \(\gamma=-\eta_0-\eta_1\) as in #467, of norm with absolute value 32 and a single dyadic support. Use the explicit global unit
\[
 u=N_{\mathbb Q(\zeta_q)^+/E}
       \left(\zeta_q^{-1}(1-\zeta_q^3)/(1-\zeta_q)\right).
\]
The cyclotomic ratio is a unit: it and its inverse are geometric sums (for the inverse use \(3^{-1}\bmod q\)), and the indicated phase makes it invariant under complex conjugation. For each conjugate of \(u\) the residue is obtained by multiplying over one representative of each pair \(\{\pm a\}\) in the corresponding cubic coset. The replay verifies the period multiplication, the norm, the dyadic support and \(\tau=(0,1,1)\). The unit ratio is explicitly nonsquare, as its character is negative in some labels at \(p=213859\).

Every good odd \(p\le n/2\) split in \(E\) is checked using the actual leading band \(H_m(X)=\sum_{j=1}^{m}X^{j-1}/j\) with \(m=\lfloor n/p^e\rfloor\). Its station set at nonidentity critical roots is \(\gcd(H_m,X^n-1)\) after relabeling by the \(p^e\)-power, since the reduction of \(p^e F_n\) equals \(X^{p^e}H_m(X^{p^e})\). Remove roots of order not divisible by 109 using \(X^9-1\): their contributions are rational and conjugate ratio signs multiply to 1. Above \(n/2\) up to \(n\) the band is 1 and there are no stations. The primes 3 and 109 have a unique place in \(E\). There are precisely 1,806 good odd primes checked; both surviving rows are linear, and exact lifts have depth one. The only two roots at \(p_0=213859\) are those of #467; the replay also independently evaluates their exact resultant unit.

| prime | orders of the odd roots divisible by 109 | normalized depth-one digits | \(A_p\) | \(B_p\) |
|---:|---:|---:|:---:|:---:|
| 9811 | 981 | 3444 | 101 | 011 |
| 10247 | 109 | 9882 | 000 | 110 |
| 213859 | 35643, 35643 | 201986, 60269 | 011 | 011 |

The dyadic right-hand side for \(A\) is \(101\) and for \(B\) is \(000\). Subtracting the complete below-degree sum and the particular fully split column \(p_0\) leaves
\[
 R_A=011,\qquad R_B=110,\qquad R_{A+B}=101.
\]
At the known p0 pair **all** three twisted marks vanish, because its two contributions agree. Nonetheless another odd \(p>n\), distinct from \(p_0\), is forced with a nonzero \(\gamma u\)-twisted mark. At that prime the two actual lane contributions differ, not merely its abstract Frobenius signatures. If one prime alone accounts for the entire residual in both lanes, its two lane contributions are distinct and both nonzero. Neither the original signed pair nor a collection of columns all lying in the equality lane can account for the remaining obligation.

This does not locate the forced prime or establish its rational valuation parity/angular unit. The two below-degree primes in the table have singleton complete station sets and already give direct witnesses here; this degree is a test of above-degree noncancellation, not a previously unresolved degree. At the known p0 pair the normalized rational unit is 174388, a nonsquare. No fully split angular-rescue counterexample is asserted.

## 3. Explicit off-diagonal and previously invisible above-degree witnesses

Three further above-degree primes were found by evaluating the actual harmonic polynomial on split critical roots and then verifying the *whole* critical gcd independently. At every prime in the following table the complete stationary set is the displayed singleton, its exact depth is one, and it follows that the rational discriminant has odd valuation there.

| prime | critical root | exact order | depth-one digit | \(A_p\) | \(B_p\) |
|---:|---:|---:|---:|:---:|:---:|
| 136033 | 98470 | 327 | 117963 | 101 | 011 |
| 190097 | 41890 | 11881 | 52367 | 101 | 101 |
| 1069291 | 816910 | 106929 | 793313 | 000 | 101 |

In particular \(1069291=10n+1\) splits in the full cyclotomic field. Its actual witness is invisible to *all three* original ratios from \(\gamma\), but visible to the twisted probe at both indices of nonzero dyadic contrast. The example at \(136033\) is an explicit off-diagonal marked prime in the interval between \(n\) and the known paired \(p_0\), and the one at \(190097\) is an above-degree odd rational witness that twisting makes invisible. This tests both directions of the visibility change on actual arithmetic. It does not prove a density for actual discriminant witnesses.

Removing all three of these explicit contributions as well still leaves \(R_A=011\), \(R_B=101\), and \(R_{A+B}=110\). Thus one more distinct above-degree off-diagonal prime remains forced, with no claim about its rational parity or angular unit.

## Verification and open obligation

Run the exact replay with Python 3 and python-flint 0.9, then the standard Lean verifier. The Lean file checks the finite two-plane mark criterion and residual arithmetic, not Kummer theory, Hilbert reciprocity or the cyclotomic norm bridge. A new selection target is to control rational parity or the angular bit on off-diagonal actual columns, not to prove that all signed columns are odd. The resulting second global constraint can also be applied after subtracting known angular-square obstructions on diagonal conductors whenever one has a suitable dyadic generator.

## Lean verification status

`Yamamura.Research.CubicUnitTwist` compiles under Lean 4.36 and is kernel-checked: finite sign arithmetic for unit twists — the twisted mark selection criterion showing invisibility at original ratios but visibility at twisted indices — and exact residual arithmetic for the n = 327² columns. Registered as graph node `cubic-unit-twist-input`. Kummer/Hilbert and local discriminant bridges remain unformalized.
