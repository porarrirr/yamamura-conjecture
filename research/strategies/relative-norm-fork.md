# Relative norms recover four companion sectors, and a tower switches its squareclass

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7641912198)), #694, #705, #706, #707, #708. Fixed constant one, mathematical exploration. The gap after the recent local calculations is pointwise: a tested degree needs a nonzero actual selector and an odd **rational** valuation that survives all conductor contributions. Calculating a projected word, or even forcing another odd ideal valuation, is not a uniform nonsquareness proof.

## Work below the largest conductor

Put $A=L F_n$ and $A_d=A(\zeta_d)$. For $d,e>1$ dividing $n$, let $K_d,K_e$ be their cyclotomic fields, $J=K_d\cap K_e=K_{\gcd(d,e)}$, and $M=K_dK_e$. For every rational prime, the summed Hilbert word of $(A_d,A_e^g)$ in $M$ is **exactly** the summed word in $J$ of
$$
 \big(N_{K_d/J} A_d,\ (N_{K_e/J} A_e)^{g|_J}\big).
$$
To see this, corestrict the cup product first to $K_d$. The norm on the second factor is the restriction of the norm from $K_e/J$, by linear disjointness over $J$. Then corestrict to $J$, using the projection formula again. The local invariants add under corestriction, giving equality for each rational prime separately. Thus an unfilterable compositum need not prevent a useful mixed equation. This agrees with #708 when $d=q,e=q^2$.

More generally for a single upper weight $A_m$ and a subgroup $H$ of $G=(\mathbf Z/m\mathbf Z)^\times$, take $B_H=N_{K_m/K_m^H} A_m$. Its self word in the quotient field is the sum of the upper self word over the translates of $H$; apply projection and $N=\prod_{h\in H}h$ in the second slot. This identity does not require odd index or odd relative degree. If $\bar G=G/H$ has cyclic odd part, apply #707's filter there. For unramified $p$, only $p$ with Frobenius **in $H$** survive. This is deliberately not a single filter that kills all nonsplit upper primes; #707's impossibility for arbitrary invariant words is unchanged. Ramified primes must still be accounted for, or verified to have unit weights.

The dyadic word is zero for the given Q3 degrees. The principal digit of $A_m$ after a square normalization is inversion invariant (#706/#707); the principal digit of its norm is the sum of these digits over each relative fibre, still inversion invariant. If complex conjugation acts nontrivially in the quotient field, it pairs embeddings without fixed points. If it belongs to $H$, every fibre already consists of inverse pairs, and the digit is zero. At real places arising in the latter case, $B_H$ is positive as a product of conjugate pairs. Consequently the global odd sum vanishes for these words. For the mixed norm word one can alternatively use equality with the original summed word, including at the dyadic and infinite places.

## Four independent sectors for the actual degree $237^2$

Set $n_0=9\cdot79^2=56169$, $m=711=9\cdot79$, and $p_0=1423$. The upper group has odd part $C_3^2\times C_{13}$, so its fully split linear quotient of #707 is zero. The four distinct subgroups of order three are
$$
 \{1,55,181\},\quad \{1,238,475\},\quad \{1,292,655\},\quad \{1,418,529\}
 \pmod{711}.
$$
Each quotient has cyclic odd part of order 39. At $3$ and $79$ the upper weight is a unit at every place: the appropriate harmonic leading polynomial is coprime to the tame cyclotomic factor. Thus all four projections discard these ramified primes (norms are also units).

At $p_0$, the critical contacts are $1054$ (order 79) and $1205$ (order 711), both depth one, normalized divided units $243,905$, regular product $1349$, and total unit $1141$, a square. For each quotient, the projected self word of the upper norm is nonzero. The mixed 79/711 word, after descent to 79, is also nonzero: on the projection at translate 4 its actual bits for $A=L F_n$ are $(0,1,1,0,1,1,0,1)$. It is invisible to trying the fully split equation in the compositum. The use of $A$ instead of $p_0F_n$ toggles all mixed bits here and does not affect the projection.

There are two **explicit full rational witnesses** in the upper sector:
| $p$ | Full critical gcd modulo $p$ | $F_{n_0}$ divided digit |
| --- | --- | --- |
| $129403$ | $X-51852$ | $101097$ |
| $238897$ | $X-218336$ | $219382$ |

Both satisfy $p\equiv1\bmod711$; full gcds, primality, root orders and divided digits are checked independently. Each gives rational valuation one in the full discriminant, not just a partial conductor.

The union of the four subgroup residue classes contains nine residues. Exact harmonic gcds through the degree and direct integer-folded polynomial gcds in $(n_0,10^7]$ show these are the **only** three odd primes of contact at conductor 711 there among these nine classes. Subtracting their three exact words leaves nonzero residual quotient words of Hamming weights $48,72,72,64$ in the displayed subgroup order. Hence for each subgroup there is another $p>10^7$, of odd ideal depth in the actual upper critical value, with $p\bmod711$ in that subgroup. Indeed the unramified relative degree at a prime splitting the quotient is one or three, and odd norm depth forces an odd upper ideal depth. Either one such prime splits completely at 711, or there are **four distinct** such primes in the four disjoint nonidentity sectors. Isolation in the full discriminant for these additional primes is not asserted. The two explicit primes in the table already give full nonsquareness at $n_0$.

## An infinite strict-Q3 tower with an actual rational witness

Let $n_a=9\cdot79^{2a}$. Use the fixed prime $p=p_0=1423$. Write $h=\lfloor\log_p n_a\rfloor$. Impose the two open mantissa windows: strict Q3 at base 2, and
$$
 56169 < n_a/p^{h-1}<56170 .
$$
The second fixes the normalized top two bands to $b=39$ and $\lfloor n_a/p^{h-1}\rfloor=56169$. At $p$, $\operatorname{ord}_{79^j}(p)=79^{j-1}$ for $j\ge2$ (by LTE, since $p-1=18\cdot79$). The leading harmonic polynomial has degree 39, so no new root of order with $79^j$ for $j\ge2$ can be a contact. The full residue gcd still consists of the same two linear contacts as at $n_0$, with no identity contact.

The mod-$p^2$ evaluations of $p^h F_{n_a}$ use only the top two bands. At either contact the Teichmüller order divides $p-1$, so $p^h$ in the monomial exponents acts trivially on the root. The normalized harmonic terms are unchanged from $n_0$ but the constant term $p$ disappears for $h\ge2$. Thus the two divided units change from $905,243$ to $904,242$, both still nonzero.

To fix the regular factor set $C=(X-1054)(X-1205)$, $K=\sum_{j=1}^{39}X^{j-1}/j$ over $\mathbf F_p$, and $T=p(p^{35}-1)$. The exact identities are $X^T=1\bmod (X-1)CK$, $p-1\mid T$ and $v_{79}(T)=1$. The regular product is computed from $(X^{n_a}-1)/((X-1)C)$ modulo $K$, the degree in its resultant, and the product of the remaining roots for the removed monomial $X$. In particular, it only depends on $n_a\bmod T$ (Frobenius powers of this product have no effect in $\mathbf F_p$). Choose $a$ in the progression $1\bmod \operatorname{ord}_{T/79}(79^2)$; then $n_a=n_0\bmod T$. The regular product is $1349$ as at the base. The full unit is now $1349\cdot904\cdot242=639\bmod p$, a nonsquare, and the full valuation is two. Thus $p$ certifies rational discriminant nonsquareness for every sufficiently large exponent in this progression satisfying the windows.

There are infinitely many such exponents. Along the progression, the two fractional logarithms rotate on the two-torus. At $a=1$ the base-2 coordinate is in the strict interior of the desired window, and the base-$p$ coordinate is at the left endpoint of the second window. Infinitely many positive times return arbitrarily close in both coordinates by compactness and simultaneous recurrence. The second coordinate of a return is never exactly zero, since $\log_p79$ is irrational. If close returns are eventually only from the negative side, subtract a previous negative return from a sufficiently later one even closer to zero: the positive time difference is close in both coordinates and approaches from the positive side in the second. This supplies a positive orbit hit in the interior, then recurrence to that interior supplies infinitely many. No independence of the two logarithms is assumed.

A separate explicit check at $a=2438916$ yields $h=2935523$, with the strict inequalities and the band window checked by integers. It need not belong to the displayed progression: its actual regular product is $956$ and $956\cdot904\cdot242$ is also a nonsquare mod $p$.

## Remaining pointwise obligation

The tower uses a specific actual contact and a narrow returning band window. The quotient method bypasses one linear obstruction and directs the forced primes, but it does not activate such a word for every $n$ or guarantee isolated companions. No final endpoint is claimed. Lean checks the disjoint-sector alternative, finite algebra and local unit arithmetic; the norm and recurrence arguments above are mathematical proofs. The companion script replays exact data; use options for the $10^7$ interval and the large tower anchor.
