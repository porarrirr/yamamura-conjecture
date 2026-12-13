# A pointwise content test at the first nonzero dyadic layer

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870), [#889](https://github.com/porarrirr/yamamura-conjecture/pull/889), and the quadratic/single-content tests [#477](https://github.com/porarrirr/yamamura-conjecture/pull/477), [#807](https://github.com/porarrirr/yamamura-conjecture/pull/807), [#882](https://github.com/porarrirr/yamamura-conjecture/pull/882). This applies to a **prescribed** degree, with no averaging or choice of blocks. The exact test is unconditional. The quantitative bound below additionally assumes Dirichlet GRH. This is not a proof that the test rejects every degree.

Use the notation $n=q^2$ in strict Q3, $E=\mathbf Q(\zeta_q)$, $a=LF_n(\zeta_q)$, $b=N_{\mathbf Q(\zeta_{q^2})/E}LF_n(\zeta_{q^2})$, and $W=N_E(a b)$, where $L=\operatorname{lcm}(1,\dots,n)$. Choose a real cyclic subfield of 2-power degree split at 2 in which 3 acts nontrivially. If 3 has exponent $j$ in its cyclic group, put $s=2^{v_2(j)}$ and pass to its degree-$2s$ subfield $K$. There the previously computed dyadic word has exact order $s$ in $t=1+X$. Fix **any** orientation $\sigma$ of the upper factor and let $T=N_{E/K}(a\,\sigma b)$. Write $e=2s$.

For each $1\le m\le s$, let $l$ be the smallest power of two greater than $m$ and put $K_l\subseteq K$ of degree $l$. Form the *actual integral element*
$$
Y_m=(N_{K/K_l}T)^{\,t^{l-1-m}} .
$$
Here choose the group-ring polynomial over $\mathbf F_2$ and lift its coefficients to 0 or 1; the exponent denotes the product of the corresponding conjugates. Let $c_m$ be the positive gcd of the coefficients of $Y_m$ in any integral basis of $K_l$.

**Unconditional pointwise test.** If $W$ is a square then at least one $m$ meets all of
$$
c_m\text{ is not a square},\qquad
c_m\equiv\begin{cases}5\bmod8&m=s,\\1\bmod8&m<s,\end{cases}
\qquad (c_m/p)=1
$$
at every odd prime $p$ that splits in $K_l$ and has a power $p^k\in(n/2,n)$. These conditions apply to each chosen orientation separately, even when the individual rational norms are squares. No factoring of a large norm or of $c_m$ is needed for the tests.

**Proof.** At a rational prime of odd order modulo $q$ form the binary valuation row of $T$ in $K$ indexed by the cyclic action. The prime splits there. At even order the row is zero by the CM norm, and the elements are units at $2,q$. Under a square $W$ the augmentation is zero at every rational prime. The first nonzero order of these rows in $t$ is some $1\le m\le s$: if all were deeper, applying $t^{e-1-s}$ would leave an even ideal but a nonzero uniform dyadic word, impossible for a totally positive element in a real 2-power subfield of prime conductor. The narrow class number is odd, since otherwise an invariant everywhere-finitely-unramified quadratic class would have a normal index-two inertia subgroup over $\mathbf Q$, giving a nontrivial finite-unramified quadratic extension of $\mathbf Q$. This also gives full unit signatures, so totally positive units are squares.

Projection to $K_l$ preserves that first order. The nonzero rows at order $m$ become the all-one vector after applying $t^{l-1-m}$, and every other row becomes zero. Thus
$$Y_m=D_m\beta^2,\quad
D_m=\prod_{\operatorname{ord}_t(\text{row})=m}p>1,$$
by even ideal plus positivity again. Every prime of $D_m$ is split in $K_l$ and unramified; $q$ is a unit case. Integer content has valuation equal to the minimum prime-ideal depth above each unramified rational prime. Consequently its squarefree part is precisely $D_m$. The dyadic word of $Y_m$ is the uniform nonzero word if $m=s$, otherwise zero, giving the residues mod 8. At an odd prime with $p^k\in(n/2,n)$, this is the largest power of $p$ not exceeding $n$, and only the coefficient at $p^k$ survives normalization modulo $p$. The actual normalized polynomial therefore reduces to a scalar times a monomial. In the product defining $T$ the scalar exponent is even (the two norm degrees differ by the odd factor $q$); roots of unity present are of odd order. Hence $Y_m$ is a unit square there and $(c_m/p)=(D_m/p)=1$.

Another simple factoring-free upper bound uses $G=N_K T/\operatorname{den}(T^{-1})$, where $\operatorname{den}$ is the least positive integer clearing the coordinates in an integral basis. At an unramified rational prime its denominator exponent is the maximum depth, whereas the norm exponent is the sum of the depths weighted by residue degree. The $q$-unit condition makes $G$ integral. Every prime of $D_m$ has at least two odd places already in $K$, so $D_m\mid G$. This isolates the depth outside the dominant place without assigning any rational prime to a chosen contact.

## Conditional size requirement

Under Dirichlet GRH,
$$
\log D_m\ \ge\ \frac{q}{5\,2^{1/4}l}-2\log q-O(1).
$$
In particular for fixed $l$ the content forced by a putative square is exponential in $q$, even when all earlier dyadic projections are silent. Also the right side lower-bounds $\log G$ for the true $m$. This strengthens the size requirement but is not used in the unconditional test.

For the analytic estimate let $J=K_l(\sqrt{D_m})$, $x=q^2/\sqrt2$, $h=(\log2)/4$. Use the prime-ideal weight
$$
w(t)=(t/x)^{-1/2}(2h-|\log(t/x)|)_+/(4h^2),
$$
with Mellin transform $x^z F(z)$, $F(z)=(\sinh(h(z-1/2))/(h(z-1/2)))^2$. Its support is exactly the first-band interval, with zero endpoints, and $w\le4$. In the weighted $2\psi_{K_l}-\psi_J$, all terms at odd prime powers $p^k$ vanish. Indeed $p$ is a unit case for the extracted content so it is unramified in both fields (the prime $q$ has no power strictly in this band). If the order of Frobenius in $K_l$ does not divide $k$, both coefficients vanish. Otherwise the relative quadratic sign is raised to $k$; for even $k$ this is automatically $+1$, and for odd $k$ the 2-power cyclotomic quotient forces $p$ split in $K_l$, so the monomial test again gives $+1$. The band can contain a power of 2; there is at most one and its total contribution is $O(l)$.

Apply the smoothed [prime-ideal explicit formula](https://arxiv.org/abs/1312.4463). The pole term is $xF(1)\ge x$; the common trivial zeros cancel except for the harmless zero term at zero. The real quadratic and cyclotomic factors are abelian, so Dirichlet GRH places all zeros at $1/2+i\gamma$, and the nontrivial zero contribution in absolute value is at most $\sqrt{x}\sum_{\rho_J}F(\rho_J)$, since $\zeta_{K_l}$ divides $\zeta_J$ and $F(\rho)\ge0$. For $B_0=\sqrt3/h<10$, the elementary bound $\operatorname{sinc}^2(u)\le3/(3+u^2)$ gives
$$
\sum_{\rho_J}F(\rho_J)\le \sum_{\rho_J}\frac{B_0^2}{B_0^2+\gamma^2}
=B_0\,\frac{\xi_J'}{\xi_J}(1/2+B_0)\le 5\log\Delta_J+O(l).
$$
The final bound follows from the completed zeta logarithmic derivative at real part $>1$ (the Euler-product term is nonpositive). The conductor-discriminant formula, using $D_m\equiv1\bmod4$ and coprimality to $q$, gives $\log\Delta_J\le l(2\log q+\log D_m)$. Rearranging yields the bound above.

Paper proof; Lean formalization not run. The remaining worst-case obligation is to exclude all the contents for the **actual** harmonic values at every residual prime square, not to show that the test is sound.

### Counting the odd places inside a contributing prime

At every prime in $D_m$, the binary row in $K_l$ has at least $2^{\operatorname{popcount}(m)}$ nonzero coordinates. Indeed in length $2^a$ write the word as $A(X)+X^{2^{a-1}}B(X)$. If $m<2^{a-1}$, the shorter word $A+B$ has the same first order and no greater weight. If $m\ge2^{a-1}$, necessarily $A=B$, so the order is $2^{a-1}+\operatorname{ord}_t A$ and the weight doubles. Induction gives the bound, and a multiple of the first-power row $(1+X)^m$ can attain it. Thus the content test limits both the rational prime mass and the number of odd places needed at each of those primes. It still allows local cancellation at a single rational prime.
