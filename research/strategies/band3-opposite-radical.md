# Paired orientations and the size of the actual Band-3 character

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871),
[#72](https://github.com/porarrirr/yamamura-conjecture/pull/72),
[#780](https://github.com/porarrirr/yamamura-conjecture/pull/780),
[#901](https://github.com/porarrirr/yamamura-conjecture/pull/901) and
[#902](https://github.com/porarrirr/yamamura-conjecture/pull/902).
These are constraints on an **auxiliary** integer, not a proof of the
odd-prime-witness or odd-composite-witness goal. Nothing assumes that
a particular root is residual. Sections 1–4 do not use GRH or abc.

## 1. Actual root and the two kinds of overlap

Put $K=\mathbf Q(\sqrt{-39})$, $\alpha=(-3+\sqrt{-39})/4$,
$\beta=\bar\alpha=3/\alpha$, $Q(X)=2X^2+3X+6$,
$G_j(X)=1+\cdots+X^{j-1}$ and
$$
 R_n=\operatorname{Res}(G_n,Q)
     =(6^n+2^n-(2\alpha)^n-(2\beta)^n)/11.
$$
For odd squares and primes $n/4<p\le n/3$ with $p>3$, the normalized
harmonic discriminant has the character of $R_n$ (#72). A **negative**
sign here suffices. A prime factor of $R_n$ outside this interval
does not by itself give any discriminant witness. Write $\mathrm{sf}(m)$
for the product of primes with odd exponent, not the radical.

Take an odd prime $q>13$, $n=q^{2h}$ with $h\ge1$. For $1\le i\le 2h$
put $r_i=q^i$, $J_i=(\Phi_{r_i}(\alpha))_{\rm odd}$ (the ideal away from 2),
$V_i=NJ_i$, $D_i=\mathrm{sf}(V_i)$. Thus $R_n=\prod_i V_i$.
In the prime-square notation of #901, $V_1=L,V_2=V$.
The two dyadic valuations of $\alpha$ are $1,-1$; consequently
$V_i=2^{\varphi(r_i)}N_{K/\mathbf Q}\Phi_{r_i}(\alpha)$.
The recurrence for $(2\alpha)^j+(2\beta)^j$ starts with $2,-3$
and has coefficients $-3,-12$; the trace is $1\bmod8$ for $j\ge2$
(check $j=2,3$, then induct). Thus $R_j\equiv5\bmod8$ for $j\ge3$,
so $V_1\equiv5$, $V_i\equiv1\bmod8$ for $i\ge2$.

Every $p\mid V_i$ splits and satisfies $p\equiv1\bmod r_i$.
Indeed $q$ is excluded by $\Phi_{q^i}(X)\equiv(X-1)^{\varphi(q^i)}$
modulo $q$ and $Q(1)=11$. At every other odd prime of $J_i$ the
residue of $\alpha$ has exact order $r_i$. The ramified cases $3,13$
and also $11$ are impossible by residue orders (at $11$ the two roots are
$1,3$). At an inert prime, $p^2\equiv1\bmod r_i$ implies $p\equiv\pm1$
since $r_i$ is an odd prime power. The plus sign fixes the root, and
the minus sign makes its norm 1 instead of 3; both are impossible.
Exact order also shows the $J_i$ are pairwise coprime **as ideals**.

Let $c$ be the product of split $p$ such that at each of its two places
$\mathfrak p,\bar{\mathfrak p}$ the **sum** of the depths
$\sum_i v_{\mathfrak p}(J_i)$, respectively
$\sum_i v_{\bar{\mathfrak p}}(J_i)$, is odd. It counts pairs within
one layer and also opposite-place pairs across two layers. If $c=1$,
each odd ideal place is the only odd place over its rational prime, and
$\mathrm{sf}(R_n)=\prod_i D_i$ with pairwise coprime factors.

## 2. Matched signs and the primitive-order requirement

Write $(x/J)$ for the quadratic residue symbol, including the actual
valuation exponents. For $1\le m<r_i$ we have
$$
 (G_m(\alpha)/J_i)=+1,\qquad
 ((1-\alpha)/J_i)=
 \begin{cases}-(q/11)&i=1,\\(q/11)&i\ge2.\end{cases}                 \tag{1}
$$
Here is the extension of #902 to these powers. For coprime $u,v$ the
odd parts of $G_u(\alpha),G_v(\alpha)$ are disjoint: a common root
would either have nontrivial order dividing both indices, or be 1 with
residue characteristic dividing both. In the two dyadic completions
the values $\alpha/2$ at the positive and $2\alpha$ at the negative
valuation are respectively $3,1\bmod8$, by the defining quadratic.
For $j\ge3$ the local square classes of $G_j$ are $3,2^{j-1}7$;
for $j=2$ they are $7,2\cdot3$. The dyadic Hilbert symbols for two
indices at least 3 are $-1,-1$; for 2 and an odd index at least 3 they
are also $-1,-1$. Index 1 is trivial. Hilbert reciprocity therefore
allows the odd symbols to be interchanged, and reduction of the larger
index modulo the smaller is exact on the latter ideal. The Euclidean
algorithm proves the sign $+1$. With base $\alpha^{q^j}$, $j\ge1$,
the two local classes instead are $1,2^{k-1}$ for geometric length
$k$; the same argument works.

Write $m=q^j b$, $q\nmid b$, $0\le j<i$. In
$G_m(\alpha)=G_{q^j}(\alpha)G_b(\alpha^{q^j})$ the second symbol is
positive by the coprime-index result, taking the quotient of the
two lengths $q^{i-j},q^{i-j-1}$ at that base. For $j>0$, the first
symbol may be interchanged since $\Phi_{q^i}(\alpha)$ is a square in
both dyadic completions when $i\ge2$. Its reduction modulo the odd
ideal of $G_{q^j}$ is $q$. The symbol $(q/R_{q^j})$ is $+1$ by
reciprocity: $R_{q^j}\equiv5\bmod8$ and
$R_{q^j}\equiv Q(1)^{q^j-1}=1\bmod q$.
For the last symbol in (1), use $\alpha-1$, whose odd ideal norm is
11 and where $\Phi_{q^i}(\alpha)$ reduces to $q$. At $i=1$ the dyadic
pairing contributes $-1$: the two local Hilbert symbols are
$(5,3)_2=1,(7/2,7)_2=-1$. For $i\ge2$ they are trivial.
Replacing $\alpha-1$ by $1-\alpha$ preserves the result since
$V_i\equiv1\bmod4$.

**Primitive pair theorem.** Suppose $(q/11)=-1$ and $i\ge2$.

* There is at least one odd ideal valuation in $J_i$, even if $V_i$
  is a square: otherwise the last symbol in (1) is $+1$.
* If $V_i$ is square then there is a rational prime carrying two odd
  valuations of $J_i$ with $\operatorname{ord}_p(3)=q^i$.
* If also $q\equiv3\bmod4$ and $V_i$ is square, at least two distinct
  odd-odd pairs have $p\equiv11\bmod12$. At these two the ratios of
  the roots' discrete logarithms have **opposite** quadratic characters
  modulo $q$. The positive ratio forces the primitive order of 3.

Proof. When $V_i$ is square, every contributing odd place belongs to a
pair at the same $p$; call the set of such $p$ by $C_i$. Let the two
residues be $z_p,w_p=z_p^{t_p}$ of exact order $q^i$. Interchange
inverts $t_p$, preserving $(t_p/q)$. They have product 3, so
$(3/p)=1$, and splitting gives $(13/p)=(-1/p)$. As
$N_{K/\mathbf Q}G_3(\alpha)=13/4$, (1) implies
$\prod_{p\in C_i}(-1/p)=+1$.

For $1\le j<q$, use (1) with $m=q^{i-1}j$. With
$u_p=z_p^{q^{i-1}}$ we obtain
$$
 \prod_{p\in C_i}\chi_p((1-u_p^j)(1-u_p^{t_pj}))=-1,                \tag{2}
$$
where $\chi_p$ is the Legendre character. If every $t_p=-1\bmod q$,
the left side is $\prod_{p\in C_i}(-1/p)$ since $u_p$ has odd order.
Thus some $t_p\ne-1\bmod q$, as required for $3=z_p^{1+t_p}$ to
have order $q^i$. Now multiply (2) for $1\le j\le(q-1)/2$.
Replacing each $t_p j$ by a signed representative permutes these
indices up to sign. Each minus sign contributes $(-1/p)$ and the
unsigned products are squares. By Gauss's lemma,
$$
 \prod_{\substack{p\in C_i\\p\equiv3\bmod4}}(t_p/q)=(-1)^{(q-1)/2}.
$$
For $q\equiv3\bmod4$ this is $-1$ on an even number of factors, so
both signs occur. Such $p$ are $11\bmod12$ by $(3/p)=1$, and the
positive ratio cannot be $-1\bmod q$.

In particular if the full $R_n$ has no unpaired odd valuation in its
top layer, a pair with $\operatorname{ord}_p(3)=n$ is forced: an odd
upper place paired across layers already has that property because
the two root orders are $n$ and a proper divisor of $n$. With no such
crossing the top norm is square, and the preceding proof applies.

**A weaker, factor-free pair test.** Still suppose $(q/11)=-1$.
For each $i\ge2$ compute $B_i=\gcd(V_i,\Phi_{r_i}(3))$.
If $B_i=1$ for all such $i$, then
$
 \mathrm{sf}(R_n)\ \ge\ (12q+1)\prod_{i=2}^{2h}(24q^i+1).
$
Indeed, a cross between layers would contribute to $B_i$ for the
higher layer by the order of the product. A square upper norm would
also contribute by the primitive pair theorem. Hence the nontrivial
$D_i$ multiply without overlap; **nonprimitive internal pairs are
still allowed**. The recurrence gives $R_j\equiv1\bmod3$ for odd
$j$, whence $D_i\equiv1\bmod3$. Combined with support and the mod-8
classes, $D_1\equiv1+12q\bmod 24q$ and $D_i\equiv1\bmod24q^i$ for
$i\ge2$. This proves the bound. For example at $q=239$ the lower
pair at 479 rules out $c=1$, but $B_2=1$ and $(239/11)=-1$.

An alternative test uses the odd part $b_i$ of the gcd of the two
integral coordinates of $(2\alpha)^{r_i}-2^{r_i}$ in the basis
$1,2\alpha$. The prime supports of $B_i$ and
$\gcd(b_i,\Phi_{r_i}(3))$ coincide, not necessarily the depths.
Indeed every prime of $\Phi_{r_i}(3)$ gives 3 exact order $r_i$
(the exceptional prime $q$ does not divide that value), excluding
$2,3,11,13$. If $\alpha$ has order $r_i$ at one place over that
prime, then $\beta=3/\alpha$ also has order dividing $r_i$ there,
so both coordinates vanish. Conversely simultaneous vanishing and
primitive product order force at least one root to have exact order
$r_i$; it is then a factor of $V_i$.

## 3. The singleton finite-field obstruction

**Pointwise bound.** If $c=1$, then $D_1\ge(2q-3)^2$. When also
$(q/11)=-1$,
$$
 \mathrm{sf}(R_n)\ \ge\
 (2q-3)^2\prod_{i=2}^{2h}(2q^i-1)^2 .                               \tag{3}
$$
Here $D_1>1$ since $V_1\equiv5\bmod8$. Under the added symbol
condition, (1) ensures an odd place in each higher layer and $c=1$
makes $D_i>1$. If $D_i$ has at least two prime factors the bound
follows from $p\equiv1\bmod 2r_i$. If $D_i=p$ is one prime, $c=1$
means there is precisely **one** odd place in $J_i$. Thus (1) gives
$\chi_p(G_m(z))=1$ for all $1\le m<r=r_i$, where $z$ is the
reduction of $\alpha$ at that place. This is the input to the Lean
theorem `Yamamura.Research.Band3Paley.geometric_bound`:
$$
 (2r-2+\chi_p(2))^2+r(1+\chi_p(1-z))^2\le p.                        \tag{4}
$$
Since $V_i/p$ is a square, $\chi_p(2)=-1$ at $i=1$ and $+1$ at
$i\ge2$. This proves (3). In particular, for $h=1$ its lower bound is
$(2q-3)^2(2q^2-1)^2$. The assertion is **conditional on the absence
of the specified pairs**, not an assertion that they never occur.

Here is the finite-field proof. Odd order makes $z$ a square, and the
last geometric sum equals $-z^{-1}$, so $\chi_p(-1)=1$ automatically.
In $A=\langle z\rangle$, distinct differences have the common sign
$\epsilon=\chi_p(1-z)$. Squaring the elements shows that non-antipodal
sums of two distinct members have sign $+1$. On $H=A\cup(-A)$ put
$\eta=1$ on $A$ and $\eta=\epsilon$ on $-A$. Then
$W(x)=\sum_{y\in H}\eta(y)\chi_p(x-y)$ equals
$\epsilon\eta(x)(2r-2+\chi_p(2))$ on $H$: the diagonal contributes
zero, the antipode accounts for $\chi_p(2)$. At zero $W(0)=\sum\eta$.
The usual correlation $\sum_x\chi_p(x-a)\chi_p(x-b)=p[a=b]-1$
follows by a fractional linear substitution. Hence
$\sum_x W(x)^2=2rp-(\sum\eta)^2$. Retaining $H$ and zero gives (4).
The Lean proof includes the correlation, weighted identity and the
reduction from the geometric sums over a finite field of odd characteristic.
The ideal-theoretic inputs in (1) are not formalized here.

A paper strengthening at $i\ge2$: if $D_i=p$ is a singleton,
$\chi_p(2)=1$ also gives $\chi_p(x-y)=\epsilon\eta(x)\eta(y)$
at antipodes. On removing $1$ and applying $x\mapsto1/(x-1)$,
all distinct differences of images have sign $\epsilon$. Rescale by
a nonsquare if necessary. By
[Hanson–Petridis, Corollary 1.5](https://arxiv.org/pdf/1905.09134#page=5),
$p\ge 1+2(2r-1)(2r-2)$. Two distinct primes already have product
at least $(2r+1)(4r+1)$; hence the stronger bound on $D_i$ holds
throughout the hypotheses of (3).

## 4. Unconditional lower bound for almost all prime roots (pairs allowed)

For each $0<\epsilon<1/4$, all but
$O_\epsilon(X^{1-\epsilon}\log X)$ primes $X\le q\le 2X$ satisfy
$\mathrm{sf}(R_{q^2})>q^{5/4-\epsilon}$. Indeed a smaller kernel is
$1+kq$ with $1\le k\ll X^{1/4-\epsilon}$ by support and the residue
5 modulo 8. Fix $k$ and put $P=X^{1/4}$. Use the split primes
$P<p<2P$ not dividing $k$, a set $\mathcal P$ of size
$M\gg P/\log P$ by the fixed-progression prime number theorem;
at most $O(1)$ primes in this interval divide $k$.

For each $p$ put $f_p(t)=\chi_p(R_{t^2})$. This is periodic on
positive integers with period $p-1$ by the split root formula,
excluding the fixed small primes. For a candidate $q$ all these signs
are nonzero, since $p<q$ and every factor of $R_{q^2}$ is $1\bmod q$.
Therefore $S(t)=\sum_{p\in\mathcal P} f_p(t)\chi_p(1+kt)$ satisfies
$S(q)=M$.

In the second moment over **all integers** in $[X,2X]$, distinct
$p,r$ have cross-term $O(P^3\log P)$. Indeed separate the classes
modulo $T=\mathrm{lcm}(p-1,r-1)<4P^2$ to make the $f$'s constant.
We have $(T,pr)=1$: for $p<r$, the only multiple of $p$ below $2P$
that could be $r-1$ is $p$, impossible for odd primes. In each class
$t=a+Tv$, the product of the two linear characters is a constant
sign times the primitive Jacobi character modulo $pr$ on a translate
of $v$ since $(kT,pr)=1$. The
[Pólya–Vinogradov bound](https://arxiv.org/abs/2001.05114)
is $O(P\log P)$ on every interval, including after deleting full periods.
Dividing the moment by $M^2$ gives $O(X/M+P^3\log P)$ candidates
per $k$, which proves the estimate. This average result does not bound
the exceptional residual set pointwise.

## 5. What a small conductor would require

This part holds as $n\to\infty$ through arbitrary odd squares. Put
$\mathfrak a=(\alpha^n-1)_{\rm odd}$,
$T=\log N\mathfrak a=\log(11R_n)=n\log6+o(1)$,
$H=\sum_{\mathfrak p\mid\mathfrak a}\log N\mathfrak p$,
$E=T-H$ and $G=\log N\gcd(\mathfrak a,\bar{\mathfrak a})$.
The norm identity uses the dyadic depth $-n$ at the pole and zero
at the other place.

**Unconditional.** $G=o(n)$ by
[Corvaja–Zannier, Corollary 1, (1.3)](https://arxiv.org/pdf/math/0311030#page=2).
Indeed $(\alpha^n,\beta^n)$ belongs to the fixed cyclic subgroup
generated by $(\alpha,\beta)$; its coordinates are multiplicatively
independent, since a relation forces equal exponents by the opposite
dyadic valuations, and $\alpha\beta=3$. The heights are
$n(\log6)/2$. With absolute height normalization $G$ is bounded by
$-2\sum_v\log^-\max(|\alpha^n-1|_v,|\beta^n-1|_v)$, with
$\log^- t=\min(0,\log t)$, so the theorem applies.

The logarithmic mass of split primes with depths exactly $(1,0)$
or $(0,1)$ is at least $T-2E-G$. For other split depths $a,b$ use
$a+b\le2((a-1)_++(b-1)_+)+2\min(a,b)$. Inert and ramified primes
are fixed by conjugation and counted in $G$ with their full ideal
norms. Excluding 11 can cost at most $\log11$ of the retained mass.
Thus
$$
 \log\mathrm{sf}(R_n)\ge T-2E-G-\log11.                                \tag{5}
$$
In particular, on any sequence with $\log\mathrm{sf}(R_n)=o(n)$,
repetition **at individual ideal places** must account for
$E\ge(\tfrac12\log6-o(1))n$; opposite orientation alone cannot do so.

**Conditional only.** Assume the fixed-field abc height inequality over
$K$ for the marked points $0,1,\infty$. The precise needed instance is
the fixed $d=2,r=3,F=XY(X-Y),P=[\alpha^n:1]$ case of the
[Moving binary forms statement in this December 2026 preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L175-L197).
No independent verification of that preprint is claimed. For each
$\delta>0$ it gives $(1-\delta)n\log6\le H+O_\delta(1)$, after
multiplying by 2; the only possible contributions not coming from
$\alpha^n-1$ are over the fixed primes 2 and 3. Hence $E=o(n)$
and (5) proves
$$
 \log\mathrm{sf}(R_n)=(\log6+o(1))n.
$$
The calculation of (5) and the height estimate do not use squareness
of the index. Thus they also apply to $r_i=q^i$, giving
$\log D_i=(r_i-r_i/q)\log6+o(r_i)$ for $i\ge2$ as $r_i$ grows:
use $\mathrm{sf}(R_{r_i})\le R_{r_i/q}D_i$ and $D_i\le V_i$.

This would exclude the small-conductor hypotheses
$\log\mathrm{sf}(R_{q^2})\le q/32$ or $\le q/(3\log n)$
eventually, not the existence of negative Band-3 signs. Even (3)
and the average result alone remain far below that exponential scale
for $n=q^2$. No abc or GRH assumption enters the Lean file.

## Replay and boundary

Run with Python 3.12.16 (standard library) and pinned Lean 4.36.0:

```sh
python3 Yamamura/Research/check_band3_paley.py
lake env lean -DwarningAsError=true Yamamura/Research/Band3Paley.lean
lake build Yamamura.Research.Band3Paley
lake env leanchecker --verbose Yamamura.Research.Band3Paley
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The Python replay proves primality of the five singleton controls by
complete recursive Lucas certificates and trial division. It checks
both signs at lower layers $q=19,43,67$ and separately at the two
smaller upper examples $q=5,7$, which are **not** used to extend the
range $q>13$. It checks that $c=1$ at
$q=17,19,23,29,43,53,67,449,463$, and that genuine pairs have lower
depths $(1,1)$ at
$(q,p)=(113,227),(239,479),(419,839),(491,983),(601,6011)$.
For these checks write $(2\alpha)^n-2^n=a+b(2\alpha)$; $1,2\alpha$
form an integral basis, so the odd part of $\gcd(a,b)$ records the
smaller split depth. The norm records the sum. The script also checks
$B_i=1$ by both gcds at every $2\le i\le2h$ for $h=2$, $q=17,19$,
and $h=1$, $q=113,239,419,491,601$. All these cases are
controls, not residual witnesses.

The next pointwise question is whether the actual opposite pairs forced
by (2) can all occur and, independently, how to obtain a negative
character **inside** the correct band for every prescribed residual
root without assuming that the conductor is small. No graph state,
fixed target or final endpoint is changed.
