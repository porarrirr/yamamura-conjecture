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

Replay Yamamura/Research/check_real_fibre_fold_survival.py with python-flint. The Lean kernel checks the count and lower bound and anchor arithmetic; the cyclotomic interpretation and relative norm are written mathematics.
