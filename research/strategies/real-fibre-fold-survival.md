# Unmatched lower conjugate parity survives real angular folding below degree

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7656162513). This extends the geometric lift of [#826](https://github.com/porarrirr/yamamura-conjecture/pull/826) to the real-norm parity visible to the symmetric unit probes of [#827](https://github.com/porarrirr/yamamura-conjecture/pull/827). Actual coefficients; Target and graph unchanged. This is not a rational nonsquareness theorem.

Let $s\ge3$ be odd, $n=s^2$, and $p\le n$ be an odd prime not dividing $s$. Use lower nonidentity roots of $X^s=1$ and upper roots of $X^n=1$ not in the lower set. The depth of a root is the valuation of $A=L_nF_n$ at its Teichmüller lift. Identify each inverse pair $\{z,z^{-1}\}$ by its real coordinate $y=z+z^{-1}$, which is two-to-one on these odd-order nonidentity roots in any such characteristic. The folded parity at $y$ is the sum of the two depths modulo two. This definition agrees with the valuation parity of the norm to the real cyclotomic algebra: in an inverse unramified orbit the norm doubles the depth, and in a split real place it adds the two conjugate depths. Denote the resulting squarefree parity polynomials by $P_L^+(Y),P_U^+(Y)$.

The map of real lower and upper coordinates is $Y\mapsto D_s(Y)$, with $D_s(z+z^{-1})=z^s+z^{-s}$; equivalently $D_0=2,D_1=Y,D_{j+1}=Y D_j-D_{j-1}$. Each real lower root has exactly $s$ distinct upper real lifts: the two geometric fibres over $z,z^{-1}$ are disjoint and paired bijectively by inversion. Lifting the lower real norm and multiplying by the upper real norm gives parity polynomial
$$
  P_{\rm merged}^+=\text{squarefree parity part of }
       P_U^+(Y)P_L^+(D_s(Y)).
$$
In particular, a shared marked real root deletes two copies. It does not count as deletion of every odd-depth geometric root in the pair.

## A quantitative noncancellation bound

Put $P=p^\nu\le n<pP$, $b=\lfloor n/P\rfloor$. The mod-$p$ harmonic reduction after normalization is $H_b(X^P)$, where $H_b(T)=\sum_{j=1}^b T^j/j$. It has at most $b-1$ nonzero geometric roots because $H_b(0)=0$, Frobenius is bijective, and its leading coefficient is nonzero. If $r=\deg P_L^+$ and $u=\deg P_U^+$, each costs at least one distinct geometric contact, hence
$$
 r+u\le b-1,\qquad
 \deg P_{\rm merged}^+\ge sr-u\ge (s+1)r-b+1.
$$
In fact $b\le s-2$: if $p<s$, then $p\le s-2$ and $b<p$; if $p>s$ then $p\ge s+2$ and $\lfloor s^2/(s+2)\rfloor\le s-2$ (also for $s=3$ directly). The case $p=s$ is excluded.

Therefore any nonzero lower folded profile leaves at least **four real geometric roots** in the merged parity profile. The merged profile can vanish below degree **only if both folded profiles separately vanish**. This is stronger than nonvanishing of the unfurled profile, which can consist entirely of matched odd/odd inverse pairs. Also every irreducible lower real factor has at least one surviving upper real orbit above it: its complete fibre has at least $s$ roots whereas the whole upper folded profile has fewer than $s$. The chosen surviving orbits above different lower factors are disjoint. Over $\mathbb F_p$, by CRT and surjectivity of finite-field norm on squareclasses, one can prescribe the corresponding fibre characters independently using polynomial probes. This last assertion is for arbitrary local polynomial probes, not for a fixed global unit subgroup.

## Directed real probes

An exact compatible norm comparison is
$$
 N_{\mathrm{real\ upper}/\mathrm{real\ lower}}(Y-t)=Y_L-D_s(t).
$$
Indeed the monic polynomial of the fibre is $D_s(Y)-Y_L$, of odd degree $s$. For the global real unit $Y$ (see #827), the fibre norm is simply $Y_L$ since $D_s(0)=0$. At a square determinant, one must still show that the angular character forced by this or another probe cannot be matched at other rational primes.

| Actual degree and site | Geometric contacts (all depth one) | Folded merged degree | Real probe and character | Full rational local |
|---|---|---:|---|---|
| $25$, $p=11$ | lower root 9 only | 5 | $Y-1$, negative | odd normalized valuation |
| $3579^2$, $p=19$ | lower root 7, upper root 17 | 3578 | $Y$, negative | square: depth 2, unit 4 |

For the second, the lower real coordinate is 18 and the upper omitted real root is 7. Thus the real folded parity polynomial is exactly $(D_{3579}(Y)-18)/(Y-7)$ and the coherent real unit has character $\chi_{19}(18\cdot7)=-1$. This rechecks the #826 mixed example after folding, and does not remove its local square.

Above degree, the corresponding exact open check is whether a real lower fibre can be covered by **alternating orientations**. For $a=z^s$ the union of geometric fibres is cut out by $X^{2s}-(a+a^{-1})X^s+1$. If every real lift is upper-marked, at least one of $F_n(X)$ and $F_n(X^{-1})$ vanishes on each inverse pair. Their product must vanish on that entire union. Equivalently in the quotient by $X^s-a$, the two length-$s$ remainder vectors of $F_n(X)$ and $F_n(X^{-1})$ have zero cyclic product (with the wrap weight $a$). Their entries are explicit shifted Cauchy rows. The separate no-full-fibre result of #826 does **not** exclude these two nonzero vectors being zero-divisors in a relatively split fibre. Neither this above-degree check nor rational parity of any forced companion is resolved here.

### A short trace excludes some alternating covers above degree

Put $\delta=p-n>0$. On the actual $n$-torsion above degree, inversion of the complete finite logarithm gives
$$
 F_n(X)+X^\delta F_n(X^{-1})
  =T_\delta(X),\qquad
 T_\delta(X)=1+X^\delta+
       \sum_{j=1}^{\delta-1}\frac{\delta}{j(\delta-j)}X^j .
$$
To verify it, write $F_n=1+H_{p-1}(X)+X^p H_{\delta-1}(X^{-1})$ in the residue algebra. Use $X^p=X^\delta$ there and $H_{p-1}(X)+X^pH_{p-1}(X^{-1})=0$ by the reversal $j\mapsto p-j$. If $T_\delta$ is a unit in the fibre algebra $k[X]/(X^s-a)$, any full alternating cover makes
$$
 u=F_n(X)/T_\delta(X)
$$
an idempotent: at every geometric root it is 0 or 1. Therefore its algebra trace must be one of the integers $0,\ldots,s$ embedded in $k$. This trace is just $s$ times the constant coefficient of its degree-$<s$ remainder, because traces of $X^i$ vanish for $1\le i<s$. Solving an $s$-row linear system over the lower residue field gives a direct obstruction with no lift of any upper factor. If $T_\delta$ is not a unit, use the direct factor on which it is invertible and bound the idempotent trace by the dimension of that factor.

At $n=25,p=43$ and $n=49,p=67$ the prime is relatively split on the order-$q^2$ field over order $q$; this condition is checked directly. For each lower residue factor the $s$-row system is invertible. In the standard coefficient basis of the listed lower factors, the traces for $25$ give $(23,41,2,39)$ and for $49$ give $(60,9)$ and $(55,32,58)$. They are all outside the prime subfield, excluding full alternating covers at these sites even though relative splitting permits zero-divisors. This is a check of the new criterion, not a claim that any such site has a stationary lower contact. The trace obstruction is not yet uniform in $s,p$.

### A fixed lower-field defect for all above-degree primes in a residue class

Fix $h\bmod n$ and do the same calculation in characteristic zero for $g=F_n(X)+X^h F_n(X^{-1})$ in the fibre over $a=\zeta_d$, $d\mid s$, $d>1$. This is the correct specialization in every characteristic $p>n$ with $p\equiv h\bmod n$. If $g$ is invertible in this fibre, put
$$
 M_h(a)=\operatorname{Tr}_{\text{fibre}}\left((F_n/g)^2-F_n/g\right).
$$
At a complex lifted root $x$, writing $u=F_n/g$, one has $\overline u=1-u$, and
$$
 u^2-u=-|F_n(x)|^2/|g(x)|^2<0 .
$$
Here $F_n(x)\ne0$ on the unit circle, as proved in #826. The trace belongs to the real subfield of $\mathbb Q(a)$ and is strictly negative in every embedding. In particular its rational norm is **nonzero**, without any assumption about rational independence of trace coordinates. Clear a fixed integer denominator that also clears the coefficients of $g^{-1}$ from the fibre expression. Every alternating cover in that congruence class, at a prime not dividing that denominator, then forces a rational prime divisor of the numerator norm of this one real trace defect. This is a degree-reduced finite obstruction in the **lower field**, as opposed to testing all contacts in both original factors. If $g$ already has a complex zero fibre component, a full cover at a prime of good reduction forces $F_n$ to vanish on that component modulo that prime; its characteristic-zero norm on the component is nonzero, giving the corresponding finite obstruction instead.

The exact modular controls above also check that the specialized defects are nonzero in all three relative-split residue fields. With $u=\sum_{j=0}^{s-1}u_jX^j$, the defect has the short expression $s(u_0^2-u_0+a\sum_{j=1}^{s-1}u_j u_{s-j})$. To make a pointwise result for arbitrary $q^2$, one still has to exclude the remaining common conductor-support primes from these lower trace candidates. Finiteness or nonzero characteristic-zero sign alone cannot do so.

Replay Yamamura/Research/check_real_fibre_fold_survival.py with python-flint. The Lean kernel checks the count and lower bound and anchor arithmetic; the cyclotomic interpretation and relative norm are written mathematics.
