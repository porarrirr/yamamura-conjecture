# Logarithmic support cuts and a near-exponential exception bound in strict Q3

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), [#456](https://github.com/porarrirr/yamamura-conjecture/pull/456), [#607](https://github.com/porarrirr/yamamura-conjecture/pull/607), [#610](https://github.com/porarrirr/yamamura-conjecture/pull/610), [#611](https://github.com/porarrirr/yamamura-conjecture/pull/611), [#612](https://github.com/porarrirr/yamamura-conjecture/pull/612). Role: mathematical research; target/exploration, route unselected. No endpoint or main merge.

## Claim

Put $N=2^K$ and let an interval of length $H$ lie in the root range for $3N/2\le s^2<7N/4$. Fix $0<\delta,\eta<1$. Uniformly for
\[
   \exp((\log N)^\delta)\le H,\qquad
   2\le B\le H^{1-\eta},\quad B\ \text{even},
\]
in any odd class $s\equiv a\bmod B$, all but
\[
 O_{\delta,\eta}\!\left(\frac HB\exp\!\left[-c_\eta
                       \frac{\log H}{\log\log N}\right]\right)
\]
roots have rank two in the **actual** parity rows of the first and full cyclotomic packets on primes greater than $c_{\delta,\eta}\log H$. Thus each of the first packet, its complementary packet, and the full discriminant has at least one odd valuation above this cutoff; at least two distinct primes occur across the packet rows. This does not force two odd valuations in the full discriminant. In a reduced class, the absolute exceptional prime-root count is
\[
 O_{\delta,\eta}\!\left(\frac{H}{\varphi(B)\log H}\exp\!\left[-c_\eta
                       \frac{\log H}{\log\log N}\right]\right).
\]
No lower count of primes in a moving progression is used. For a fixed reduced class these yield the corresponding relative prime bound up to constants in power-short windows where the [short-interval prime theorem](https://arxiv.org/pdf/math/0701577), Lemma 6, supplies the denominator (e.g. length at least root-scale to the power $7/12+\epsilon$). Thresholds depend on the fixed parameters. In the proof one can more generally take $Y=c\,r\log(2r)$ with $r$ defined below whenever $r\to\infty$; the lower bound on $H$ turns this into a cutoff proportional to $\log H$.

The delta is simultaneous: #456 has the weaker rate $\exp(-c(\log H)^\alpha)$ for any fixed $\alpha<1$ without a growing support cutoff; #607 has a fixed cutoff and a polylogarithmic rate; #611 gives logarithmic cutoffs on **selected** subfamilies. Here almost all roots satisfy the growing cutoff, including odd composite roots and compatible moving progressions. The obstruction in #612 is compatible: surviving large witnesses may lie above every prime certified locally square in one of its cells. The proof does not resolve any prescribed exceptional degree merely from the bound.

## 1. Actual integer packets, with singular rows retained as erasures

Let $L=\operatorname{lcm}(1,\ldots,n)$, $n=s^2$, $S_m=(X^m-1)/(X-1)$, and put
\[
 A=\operatorname{Res}(S_s,LF_n),\qquad J=\operatorname{Res}(S_n,LF_n).
\]
They are positive integers: the roots of $S_s,S_n$ are nonreal conjugate pairs, and $F_n$ is separable with $F_n'=S_n$ (irreducibility and the reduction are summarized in [Cullinan–Gajek-Leonard](https://math.colgate.edu/~integers/z39/z39.pdf)). The complementary integer packet is $J/A$ because $S_s\mid S_n$. As $n\equiv1\bmod4$, the discriminant is $n L^{1-n}J$, a positive square times $J$. The products $A,J,AJ$ represent the three possible nonzero linear combinations of the parity columns; $AJ$ represents $J/A$.

For a Band-2 prime $p>3$ with $2p^e\le n<3p^e$, the reduction of $p^e F_n$ is $(X+X^2/2)^{p^e}$. The quotient $L/p^e$ is a $p$-unit, and its contribution to a resultant with $S_m$ is to exponent $m-1$, even. Reverse the resultant with the quadratic (even sign), evaluate at its two roots $0,-2$, and use $S_m(0)=1$. The first and full characters, **including zero**, are exactly $\chi_p(S_s(-2))$ and $\chi_p(S_n(-2))$. This proof does not require $p\nmid s$: all polynomial reductions and resultants use the monic first polynomial. Nonzero characters of $AJ$ are products of the characters; zero is an erased row, not a positive sign or evidence of an even valuation.

For each possible positive squarefree kernel $d$ supported on primes $\le Y$ there is a fixed predicted sign vector $(\chi_{p_i}(d))_i$ when $Y<\min_i p_i$. If $U=A,J,$ or $AJ$ has kernel $d$, then its observed character agrees with that vector on every nonzero row: $U=d v^2$ for an integer $v$. It may be zero when $p_i\mid v$, even if all odd-valuation support is small. We therefore allow zero to fit **either** prescribed bit. There are at most $2^{\pi(Y)}$ prescribed vectors, and avoiding all of them for each of the three products gives rank two on primes $>Y$. The same proof works with any given set of at most $\pi(Y)$ nuisance primes below the detector interval.

## 2. Polylog scale, genuinely short prime intervals

Set $W_0=(\log N/\log\log N)^{128}$, $e=\lfloor\log N/\log W_0\rfloor$, and use the common Band-2 pocket
\[
 I=((3N/5)^{1/e},(7N/10)^{1/e}],\quad P=(7N/10)^{1/e},\quad w=|I|.
\]
It works across all of strict Q3 since $2(7N/10)<3N/2$ and $3(3N/5)>7N/4$. Rounding $e$ changes $\log P$ from $\log W_0$ by $O((\log W_0)^2/\log N)=o(1)$. Also $w/P=1-(6/7)^{1/e}\sim\log(7/6)/e$. Hence $w\ge P^{\beta}$ for large $N$, where $\beta=991/1000<1-1/128$.

Among primes $p\in I$ with $p\equiv3\bmod8$, we need a positive fraction with an odd prime $Q>P^{3/5}$ dividing $p-1$. In this interval classical endpoint Bombieri–Vinogradov with a log saving is not enough. Use [Timofeev, Corollary to Theorem 1](https://doi.org/10.1070/IM1988v030n02ABEH001013), first range: $w\ge P^{3/5}(\log P)^{2(A+64)+1}$ and level $wP^{-1/2}(\log P)^{-A-64}$. Our level contains $8P^{49/100}$ because $\beta>1/2+49/100$. To pass from $\Lambda$ to primes summed with log weights, use the bound $O(\sqrt P\log^2 P)$ for powers globally, or the corollary's coprime comparison plus short-interval PNT. **Summed** prime-power correction over the moduli $8\ell^j$ must not multiply that global bound by $P^{.49}$. Each prime power $z$ in $I$ contributes only for $\ell^j\mid z-1$, so $\sum_{\ell^j\mid z-1}\log\ell=\log(z-1)$; the total correction for the weighted progression sum is $O(\sqrt P\log^3 P)=o(w)$.

Here are the weight calculations, with $p$ counted in the fixed class $3\bmod8$:
* Total $\sum_p\log(p-1)=(1+o(1))w/4$, by the $q=8$ case and $\log(p-1)=\log p+O(1/P)$.
* For odd prime powers $\ell^j\le P^{.49}$, CRT gives one reduced class modulo $8\ell^j$. The short BV theorem and partial summation in the prime weight $\log p$ give $(.49+o(1))w/4$ for the contribution $\sum_p\sum_{\ell^j\mid p-1}\log\ell$. Equivalently divide each $\log p$ by $\log P$ with relative error $O(w/(P\log P))$, use $\sum_{\ell^j\le z}\log\ell/\varphi(\ell^j)=\log z+O(1)$, and absorb the maximum factor $\log\ell$ into the log saving. The 2-part is just $\log 2$ per prime. The prime powers $\ell^j>P^{.49}$, $j\ge2$, cost $O(P^{.755}\log^2 P)$ by $P/\ell^j+1$, splitting $\ell$ at $P^{.245}$.
* For $.49<\log\ell/\log P\le.60$, the [interval Brun–Titchmarsh theorem of Montgomery–Vaughan](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=12) gives an upper bound $(2\log((\beta-.49)/(\beta-.60))+o(1))w/4$ by partial summation in $\sum_\ell\log\ell/(\ell-1)$, since $\log(w/(8\ell))\ge(\beta-\log\ell/\log P)\log P-O(1)$.

The two main fractions sum to less than $.99$ even with the upper bound $\log(1+t)\le t-t^2/2+t^3/3$, $t=110/391$. Thus $\gg w/\log P$ primes possess such a $Q$. It is unique and exact to exponent one. Write $r_p=-2\bmod p$; this has odd order since $p\equiv3\bmod8$. If $Q$ does not divide its order, the order is at most $P^{.40}$; the number of such primes is $O(P^{.80})$ by the logarithm of $\prod_{j\le P^{.40}}|(-2)^j-1|$. Discard $Q$ dividing $B$ at cost $O((\log B/\log P)(P^{.40}+1))$. Greedily select
\[
 r=\left\lfloor\frac{\eta\log H}{4\log P}\right\rfloor
\]
detectors with distinct $Q_i$. Each previous $Q_i$ rules out at most $P^{.40}+1$ primes; the total losses are $o(w/\log P)$, because $\log B,\log H\ll\log N=P^{1/128+o(1)}$. Write $d_i=\operatorname{ord}_{p_i}(-2)=Q_i b_i$. No $Q_i$ divides a different $b_j$, since $p_j-1\le P$ already contains $Q_j>P^{.60}$.

## 3. Uniform two-sided rejection on every private fiber

Condition on a residue modulo $M_0=\operatorname{lcm}(B,b_1,\ldots,b_r)$. At prime $p_i$ abbreviate the private residue by $t\in\mathbb F_Q$. With $h=r_p^{e_Q}$ where $e_Q$ is the CRT idempotent $1\bmod Q,0\bmod b$, one has
\[
 \chi(A)=\chi_p((u h^t-1)/(r_p-1)),\qquad
 \chi(J)=\chi_p((v h^{t^2}-1)/(r_p-1)).
\]
Here $u$ and $v$ are fixed powers of $r_p$, of odd order, and $h$ generates the subgroup of order $Q$. In particular neither $u$ nor $v$ equals $-1$. The full character is unchanged by private reflection $t\mapsto-t$.

**Full packet.** For either sign $\epsilon$, put $a(t)=\chi_p((v h^t-1)/(r_p-1))$ and take a nonsquare multiplier $\kappa$ modulo $Q$ with $2\le\kappa\ll Q^{4/25}$ for large $Q$, by [Burgess's bound](https://doi.org/10.1112/S0025579300001157). Apply the usual multiplicative Weil bound on the order-$Q$ subgroup to the two functions with arguments $x,x^\kappa$ and to their product. Subgroup expansion into characters trivial on the subgroup has total normalized coefficient weight one. The polynomial factors $vX-1$ and $vX^\kappa-1$ have distinct nonzero roots internally; the product retains a nonzero odd-multiplicity root since $\kappa\ge2$. Therefore an additional twist at zero cannot make the character trivial. Each sum is $O((\kappa+2)\sqrt P)$ uniformly in the baseline. Expanding $(1+\epsilon a(t))(1+\epsilon a(\kappa t))/4$ and correcting at most two zero locations and $t=0$ gives at least $Q/4-O((\kappa+2)\sqrt P)-3$ nonzero exponents with both signs equal to $\epsilon$. Each pair contains exactly one square exponent, and each square exponent has at most two such preimages; each nonzero square exponent has two roots. Thus at least $(1/4-o(1))Q$ roots carry $\epsilon$. The relative error is $O(P^{-1/250})$ from $(3/5)(1-4/25)-1/2=1/250$.

**First packet and mixed product.** Let $x=h^t$. The product of the first signs at $t$ and $-t$ is the character of $x^{-1}(ux-1)(u-x)$, since the denominators are square. For $u\ne1$, the two nonzero roots $u,u^{-1}$ are distinct ($u\ne-1$). Subgroup orthogonality and the quadratic Weil bound show the pair product is negative at $Q/2-O(\sqrt P)-O(1)$ exponents. For $u=1$ it is negative at every $x\ne1$ because it is the character of $-(x-1)^2/x$, $x$ is square and $p\equiv3\bmod4$. Matched opposite signs at $t$ and $-t$ split evenly. For $AJ$, discard the at most two private residues where $J$ is zero, then reflection still gives opposite signs since $J$ is invariant. This proves each sign at $(1/4-o(1))Q$ exponents for both products. Discarding the zero private residue keeps the lower bound $1/5$ on either the full or the unit fiber, for large $N$.

In all three cases, even if every singular row is considered compatible with a prediction, its compatible fraction is at most $4/5$ on every private fiber: the opposite **nonzero** sign is sufficient to reject it. Neither independence of first/full signs *within* one row nor any distribution of squareclasses of the actual integers is assumed.

## 4. CRT, moving progressions, and actual support

Let $M=M_0\prod_i Q_i=\operatorname{lcm}(B,d_1,\ldots,d_r)$. Then $M\le BP^r\le H^{1-3\eta/4}$. For each conditioned class modulo $M_0$ extending $a\bmod B$, the private coordinates are independent on complete CRT fibers, including on unit fibers when the input must be prime. Each fixed prediction matches at most $(4/5)^r$ of these fibers. The union for the three products has fraction at most $3\cdot 2^{\pi(Y)}(4/5)^r$.

Take $Y=c_0 r\log(2r)$ with a sufficiently small absolute $c_0>0$. The elementary upper bound for $\pi(Y)$ ensures $\pi(Y)\log 2\le r\log(5/4)/2$ for large $r$. This is an exponential saving in $r$. Because $\log P\asymp\log\log N$ and $\log H\ge(\log N)^\delta$, $\log r\gg_\delta\log\log N$ and $Y\gg_{\delta,\eta}\log H$. Also $Y<\min p_i$. There are $M/B$ classes to count, each with at most $H/M+1$ integer inputs. For prime inputs in a reduced class there are $\varphi(M)/\varphi(B)$ unit classes; Brun–Titchmarsh bounds each by $O_\eta(H/(\varphi(M)\log H))$. The at most $\omega(M)$ input primes dividing $M$ are negligible here since $\varphi(B)\le H^{1-\eta}$ and $r=o(\log H)$. This proves the counts. In particular the result applies inside a same-band local desert cell from #612 whenever its side modulus and its cell length satisfy the displayed hypotheses. It gives almost-all actual rank *inside* that progression, not just outside the desert.

**Fixed-factor-rank extension.** The same proof applies to any fixed number $k\ge2$ of odd input factors in separate intervals of length $H$ whose product squares all lie in the block (and compatible individual classes with the same size bound). Use $A_j=\operatorname{Res}(S_{s_j},LF_n)$ with $n=(\prod s_j)^2$, and $J$. Conditionally on the side baselines, private variables are independent across probes and factors. For a nonempty product of packet columns containing $A_j$, condition on the other private variables. A zero from another included first packet or a zero of one of those other private variables costs $O_k(1/Q)$ overall. Reflect $s_j$ privately; the full exponent $(\prod_i s_i)^2$ is invariant and the first packet changes sign on the opposite-sign pairs just counted. If $J$ is included, it has at most two zeros in the free coordinate, since the other private variables are nonzero. If the product contains only $J$, use the full-packet argument after the invertible scaling of the private coordinate by the other private variables' product. Thus every nonzero combination has the same $4/5$ compatibility upper bound for large $N$; the union costs only the extra constant $2^{k+1}-1$. Multiplying the integer or prime progression estimates over the input boxes proves rank $k+1$ on the actual parity rows outside the logarithmic cutoff for all but the indicated exponentially small fraction of the product population (or the corresponding absolute prime-tuple bound). If primes dividing $M$ occur in a tuple they are negligible by the same power gap, using Brun–Titchmarsh for the other input classes modulo $B$. This rank counts parity rows on actual primes; it does not count how many such primes survive in the full discriminant.

## 5. Independent finite check and the pointwise gap

The self-contained Python checker constructs 95 probes in the common depth-two pocket at $K=34$, verifies the large private factors and enumerates its nuisance columns through 199. For $s=160531$ and $s=160647$ (the latter has a real singular row at $p=107099$, erased, not assigned a sign), each of $A,J,AJ$ increases the masked rank from 46 to 47. This proves rank two across genuine odd-valuation rows above 199 at both degrees; no identity of the outside odd primes is asserted. Six explicit parity masks are replayed by a separate composite-modulus Jacobi algorithm. The independent direct scaled-polynomial resultant algorithm checks 42 small packets. The reflection implementation is checked on 14,618 private pairs, plus the refuted even-order shortcut in the companion note. This finite anchor is not an extension of the exhaustive range in #610.

Lean checks the private square reflection, nonzero mixed sign transfer, finite product/union count with erasures, and the exact analytic exponent inequalities. The anchor module also kernel-checks the primality and band of every selected probe, the singular character, two independent projected rows at the erasure anchor, and the composite-mask Euler tests up through 199. Quadratic reciprocity transfers the latter arithmetic to the nuisance characters: both composite mask moduli are 1 mod 8. The analytic prime selection/character-sum arguments and the bridge to actual discriminants are prose, not a Lean proof of the conjecture. Replay: `python3 Yamamura/Research/check_private_order_log_cut.py`; `python3 -m unittest discover -s tests`; `python3 scripts/verify.py`. Python 3.12.16 exact replay: about 0.34 s / 10,368 KiB. The first draft attempted kernel primality by the exhaustive default decidable instance on every large probe (Lean exited 137); the final anchor uses norm_num prime certificates plus composite-mask reciprocity instead. The ordinary verifier and all eight repository tests were replayed on the final source.

**First missing goal:** for a specified odd $s$ that can belong to the surviving fraction, prove that at least one actual odd valuation survives, or couple the surviving residue patterns across degrees with an independent algebraic obstruction. Cardinality alone cannot do this: the upper bound still grows without limit with $H$. Fixed sign banks can be simultaneously blind; even here conditioning on many fibers does not say which observed root is exceptional. Do not use a density theorem as a pointwise selector.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PrivateOrderLogCut`, `Yamamura.Research.PrivateOrderLogCutAnchor` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,206 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.PrivateOrderLogCut` and `.PrivateOrderLogCutAnchor` compile under Lean 4.36 and are kernel-checked: erasure counting and the pattern union bound forcing large odd support, reflection lemmas, analytic budgets, exact dual masks with all probe primalities at the singular K=34 anchor. Registered as graph nodes `private-order-log-cut-input` and `private-order-log-cut-anchor-input`. The analytic proof and discriminant connection remain unformalized.
