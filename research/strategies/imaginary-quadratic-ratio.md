# An unconditional imaginary-quadratic odd place for the actual ratio

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7662870974), #717 (different real-quadratic sector), #719 (scope of local signatures), #689 (odd ideals before projection and a different uniformizer test), #796, #861 and #863. Exploration on the fixed target; no edits to the endpoint, route, graph or verifier.

## Statement

Let $q\equiv23\bmod24$ be a prime, $a\ge1$, and $n=q^{2a}$ in the strict third dyadic quarter. Set $M=2^k$ with $3M/2<n<7M/4$, $L=\operatorname{lcm}(1,\ldots,n)$ and $A=LF_n$. Let $K_j=\mathbf Q(\zeta_{q^j})$, $E=\mathbf Q(\sqrt{-q})\subset K_1$, and put
$$
 \gamma=-\prod_{j=1}^{2a}N_{K_j/E}(A(\zeta_{q^j})).
$$
The norm of $\gamma$ has the discriminant's rational squareclass: $N_{E/\mathbf Q}(-1)=1$, and the discriminant prefactor $nL^{-(n-1)}$ is a rational square. For $a=1$, the product represents the same squareclass as the user's actual upper/lower quotient, both over $E$ before taking rational norms and over $\mathbf Q$ afterwards (in the signed case include the displayed sign over $E$).

**Unconditional result, for each such prescribed base:** the actual $\gamma$ has an odd ideal valuation at an odd prime of $E$ other than the prime above $q$. More precisely, the odd-place Hilbert product is negative separately for (i) any generator of an odd power of either dyadic prime and (ii) the ramified uniformizer $\tau=\sqrt{-q}$. Each therefore marks some odd ideal by a nonsquare residue; it need not be the same ideal. No initial harmonic contact or auxiliary prime search is assumed. The new point is that an odd ideal survives the **common imaginary-quadratic contraction of the actual combined norm**, not the first odd ideal in the unprojected cyclotomic fields.

**Limit and constrained rational cancellation:** if the rational norm of $\gamma$ is square then $\gamma=\epsilon d x^2$, where $\epsilon=\pm1$, $d$ is a positive odd squarefree rational integer coprime to $q$, and $x\in E^\times$. Every split prime factor of $d$ is odd at *both* labelled ideals, and every inert factor is odd at its sole ideal with rational residue degree two. Necessarily
$$
 \left(\frac{2}{d}\right)=\left(\frac{q}{d}\right)=-1.
$$
In particular, if $d$ has only one prime, it is either split and $3\bmod8$, or inert and $5\bmod8$. These are necessary conditions, not an exclusion of the residual set. An actual inert square-local example appears below.

## Exact dyadic period computation

For an odd root of unity $z$, write $w=z^{M/4}$ and $A_0(z)=M F_n(z)z^{-M}$. The coefficients with 2-adic valuation less than three are exactly the indices $M/4,M/2,3M/4,M,5M/4,3M/2$; the next $7M/4$ is excluded. Mod 8,
$$
 A_0(z)=1+2h(w)+4u(w),\quad
 h(w)=w^{-2}-w^2,\quad u(w)=w^{-3}+w^{-1}+w.
$$
All equalities stated mod 8 are in the dyadically integral cyclotomic algebra. First, in a relative fibre $K_j/K_{j-1}$ for $j\ge2$, the $w$ values are $w\mu_q$. The sums of $h$ and $u$ vanish since $q>3$. The sum of the squared $h$ values is $-2q$, since the exponents $\pm4$ sum to zero. Thus the unordered cross sum of $h$ is $q$ **before** reduction modulo 8. The precision-eight product expansion gives
$$
 N_{K_j/K_{j-1}}(A_0(\zeta_{q^j}))\equiv 1+4q\equiv5\bmod8.
$$
Its further norm to $E$ is still 5 since $[K_{j-1}:E]$ is odd.

Now put $\tau=\sum_{t\bmod q}\left(\frac tq\right)\zeta_q^t$, so $\bar\tau=-\tau$ and $\tau\bar\tau=q$, hence $\tau^2=-q$. The latter Gauss identity follows by expanding the squared norm, substituting $a=bt$ with $b\ne0$, and summing $\zeta_q^{b(t-1)}$, which yields $q-1$ at $t=1$ and $-1$ elsewhere. The two periods are $\eta_\pm=(-1\pm\tau)/2$. Because 2 and 3 are squares modulo $q$ and $-1$ is a nonsquare, over the square-labelled half the sums of $h,u,h^2$ are respectively
$$
 -\tau,\qquad \eta_--1,\qquad \eta_-+\eta_+-2(q-1)/2=-q.
$$
The unordered cross sum is therefore zero, from $\tau^2=-q$. The lower normalized norm is
$$
 1-2\tau+4(\eta_--1)=-5-4\tau\equiv7\bmod8,
$$
because $\tau=1+2\eta_+$. The conjugate half has the same residue. More generally for $q>3$, $q\equiv3\bmod4$, the lower residue is 7 when $\left(\frac2q\right)=\left(\frac3q\right)$, and 3 when they differ; the shifts of the periods by powers of 2 do not affect these two residues. This follows by writing $\delta=\left(\frac{M/4}q\right)$, giving $\sum h=-\delta\left(\frac2q\right)\tau$ and $\sum u=\eta_{-\delta(3/q)}-1$, with the same zero cross sum. The argument for an odd marked ideal below also needs that 2 splits in $E$, so the case $q\equiv19\bmod24$ is not included.

The original element $A(z)$ differs from $A_0(z)$ by $(L/M)z^M$. The root-of-unity factor is square, and the odd rational factor occurs with even exponent in the complete product, because all $2a$ degrees $[K_j:E]$ are odd. Thus after removing a dyadic square the signed element $\gamma$ is $-7\cdot5^{2a-1}\equiv5\bmod8$ at **both** places over 2. In particular the unsigned projected quotient at a prime square has dyadic squareclass 3. They are both copies of $\mathbf Q_2$ since $-q\equiv1\bmod8$, so this is the nontrivial unramified quadratic class at each. At $q$, $q^{2a}F_n\equiv X^n\bmod q$ is a unit at all torsion roots. Each integral harmonic value reduces at the ramified prime to $L/q^{2a}$; the total exponent in the projection is even. The residue of $\gamma$ at the prime of $E$ over $q$ is therefore **minus a nonzero square**, so a unit and nonsquare there.

## Why this forces an odd ideal, and what rational norm forgets

The class group of $E$ has odd order. Here is the elementary 2-torsion argument. If a fractional ideal class has order dividing 2, use $[\bar{\mathfrak a}]=[\mathfrak a]^{-1}$ to write $\bar{\mathfrak a}=(v)\mathfrak a$ with $v\bar v=1$. Write $v=y/\bar y$ (take $y=1+v$ except $v=-1$, when $y=\tau$). Then $(y)\mathfrak a$ is conjugation invariant. Its split-prime factors are paired, inert factors are rational ideals, and the only ramified prime is $(\tau)$, so its class is trivial. Consequently every dyadic prime has a principal odd power.

For a generator $\pi$ of such an odd power, Hilbert reciprocity over $E$ has dyadic product $-1$: the class 5 pairs negatively exactly with an odd valuation, and $\pi$ is odd at one dyadic place and a unit at the other. At complex places the form is split. At odd places $\pi$ is a unit, so the tame symbol equals $\chi_{\mathfrak p}(\pi)^{v_{\mathfrak p}(\gamma)}$. The $q$-place contributes trivially by the preceding unit check. The odd-place product must be $-1$. This proves the asserted marked odd ideal for every prescribed $q,a$ in scope. Alternatively, if all odd valuations were even, all valuations would be even; the odd class group and units $\pm1$ would make $\gamma$ a square up to sign, contrary to its dyadic class 5. 
A second type of local mark comes from $\tau=\sqrt{-q}$. At the prime over $q$, $\tau$ is a uniformizer and $\gamma$ is a nonsquare unit, so the Hilbert symbol is $-1$. At both dyadic places $\tau$ is a unit and hence pairs trivially with the unramified class 5. At every other odd place it is a unit, so the product over those places of $\chi_{\mathfrak p}(\tau)^{v_{\mathfrak p}(\gamma)}$ is $-1$. At an inert prime its residue sign is $\left(\frac qp\right)$ by the residue norm $N(\tau)=q$; the product of its signs at two split places is the same character. The dyadic-generator character similarly descends on inert or split-shared contributions to $\left(\frac 2p\right)$. Thus both rational character constraints below also follow directly by comparing the two Hilbert products.

For the global Hilbert product and tame formulas see [Milne, Class Field Theory](https://www.math.ucsd.edu/~csorense/teaching/math204B_W19/Milne_CFT.pdf).

However, rational norm parity is the sum of the two labelled parities at a split prime, and twice the ideal parity at an inert prime. If the rational norm is square, choose $d$ to include exactly the odd inert ideals and the shared split pairs; then $(\gamma/d)$ is an ideal square. Odd class number and the unit group give the representation $\gamma=\epsilon d x^2$. The 2-adic unit class implies $\epsilon d\equiv5\bmod8$, so $(2/d)=-1$ and $(-1/d)=\epsilon$. The ramified-unit class gives $(d/q)=-\epsilon$. Quadratic reciprocity now gives $(q/d)=(-1/d)(d/q)=-1$. These are genuinely two rational character conditions (one at 2 and one at $q$), but do not by themselves give a private split valuation. A purely scalar countermodel at $q=239$ is $\gamma=13$ (inert) or $\gamma=-3$ (split-shared). Both are 5 mod 8, nonsquare units at $q$, and have square rational norm. They are not asserted to be the actual norm.

## Actual arithmetic: a private split witness and an inert cancellation

At $239^2=57121$, choose $\pi=(249+17\tau)/2$, whose norm is $2^{15}$. Its dyadic supports are disjoint from those of its conjugate (their sum 249 is odd), thus it generates the 15th power of one dyadic prime. At $p=5737$ the complete actual stationary gcd is $X-2993$, of order 239, with lift 10817238 and divided digit 3703. Thus the full rational discriminant valuation is $1-(n-1)$, odd, and both dyadic-unit probes are negative at that ideal. The Gauss coordinate at the contact is $\tau=2316\bmod5737$, giving $\pi=5468$; the conjugate is a nonresidue as well, and the ramified-uniformizer residue $\tau=2316$ is a nonsquare at this very contact. The other control $p=479$ has unique root 105, divided digit 259, but the two probe residues are squares. Both GCDs and lifts are replayed independently with literal normalized input and two evaluation orders. This checks an actual named marked prime; it does not extend verified degree coverage.

For a genuine instance where the imaginary projection is odd but the full rational local class is square, take fixed $q=503$, $p=2011$. Then $p\equiv-1\bmod503$, $p^2\not\equiv1\bmod503^2$, $p$ is inert in $E$, and $(2/p)=-1$. At all the following degrees the actual leading harmonic digit is 944, and the whole stationary set consists of the order-503 factor $X^2+368X+1$. Higher conductors have residue degree at least $1006>944$ and no contact. The factor has depth one, so the imaginary valuation is odd but the total normalized rational valuation is exactly two. At $n=503^{55240}$ the full divided discriminant unit at 2011 is 1433, a square, while the contact-free unit at 11 is 6, a nonresidue. At $503^{53522}$ the same inert factor and depth instead give the nonsquare 560. In particular, at the first seed the inert place can itself supply the negative Hilbert product for **either** dyadic probe, since at an inert prime their residue symbols are $(2/p)=-1$, yet it is locally square over the rationals. However $\left(\frac{503}{2011}\right)=+1$, so it contributes **positively** to the second, ramified-uniformizer product. Consequently a different rational prime must supply an odd ideal with a negative $\tau$ sign, independently of the angular witness at 11. Neither the existence of this further ideal nor the local square at 2011 implies an odd valuation in the full rational norm.

The pairs (regular unit, divided quadratic norm) are (608,925) at $a=26761$ and (1882,6) at $a=27620$. All interval comparisons at the two seeds use exact integers. The upper reductions use the actual first two base-2011 digits; the second truncated harmonic prefix is independently computed by grouped residues and a direct residue loop modulo $p^2$. Whole regular products use the factor-degree exponent period of $H_b(X)(X-1)J(X)$ and exact geometric quotient division. The normalized local unit includes $n$, the regular product, and the norm of the degree-two divided digit. To see infinite recurrence, keep $a$ in the same exponent progression modulo the multiplicative order of $q^2$ in the prime-to-$q$ part of the finite polynomial periods. The $q$-primary part is already zero at the seeds and remains zero. Simultaneous small returns of this progression in the rotations $\log_2(q^2),\log_{2011}(q^2),\log_{11}(q^2)$ preserve all the strict band margins, producing arbitrarily large exponents (the first nonsquare-at-2011 control only needs the bases 2 and 2011). Pigeonhole on the torus suffices; no independence of logarithms is assumed.

## Replay and gap

~~~sh
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 Yamamura/Research/check_imaginary_quadratic_ratio.py
python3 Yamamura/Research/check_imaginary_inert_cancellation.py
lake env lean Yamamura/Research/ImaginaryQuadraticRatio.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py --report /tmp/imaginary-imports.json
~~~

Lean checks the precision-eight expansion, cross coefficient, dyadic residue arithmetic, two-label rational parity identity and the stated Euler tests. Cyclotomic and Hilbert product links are written proofs; Python exact checks cover the normalized polynomial arithmetic, dyadic products and actual contacts.

First unresolved: in this prescribed $q\equiv23\bmod24$ sector, force a private split odd parity or an angular rational nonsquare, rather than a negative imaginary probe supplied by an inert or shared split place. The explicit inert family shows why passing from the imaginary projection back to $\mathbf Q$ requires an additional idea.
