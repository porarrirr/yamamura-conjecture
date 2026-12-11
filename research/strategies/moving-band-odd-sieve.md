# Simultaneous odd full valuations in every large strict Q3 block

Refs #1, #497, #576, #581, #591, #597, #600 and #601. Target/exploration.
No fixed proof target, route or verifier changes.

## Blockwise theorem

Let $N=2^K$ with sufficiently large $K$. Put
$$
e=\left\lfloor\frac{\log N}{4\log\log N}\right\rfloor,\qquad R=\lfloor e/4\rfloor.
$$
There is a **single set of $R$ distinct primes shared by the entire block**,
all $p=(1+o(1))(\log N)^4$, such that at least $cN^{1/4}$ odd squares
$n\in[3N/2,7N/4)$ have
$$
 v_p(\operatorname{disc}F_n)=1-e(n-1)
$$
at **each** selected prime. Here $c>0$ is absolute and
$R\sim\log N/(16\log\log N)$. In fact this holds on a $1-o(1)$ fraction of
one explicit progression of odd roots in the block. This is an actual
odd valuation of the full rational discriminant, not separate-factor
rank or mere existence on a recurring subsequence of blocks. It does
not certify an arbitrary prescribed square.

## Actual local formula

Use $p>3$, $p\equiv3\bmod 8$, $2p^e\le n<3p^e$, $p\nmid n$, $e\ge2$.
The reduction of $A=p^eF_n$ is $H_2(X)^{p^e}$ for
$H_2=X+X^2/2$. Its only possible zero among the nonidentity $n$-th
roots is $r=-2\bmod p$. Let $d=\operatorname{ord}_p(-2)$.
Quadratic reciprocity gives $(-2/p)=1$ and $(p-1)/2$ is odd, so
$d\mid(p-1)/2$. If $d\mid n$, then $r$ is a simple root of
$S_n=(X^n-1)/(X-1)$, since $p\nmid n$.

Let $R_p=(-2)^p\bmod p^2$. Euler's theorem gives $R_p^p=R_p\bmod p^2$;
it is the unique lift of $r$ to an $n$-th root modulo $p^2$. Write
$m=\lfloor n/p^{e-1}\rfloor-2p$. Terms indexed by $j$ not divisible by
$p^{e-1}$ vanish modulo $p^2$ in $A$. The normalized constant $p^e$
vanishes too. Reindex the remaining terms, and use $R_p^p=R_p$.
After dividing by $p$,
$$
 U_p(m)=\frac{R_p+R_p^2/2}{p}+(1+r)\Lambda(r)+r^2 T_m(r)\pmod p,
 \qquad \Lambda(r)=T_{p-1}(r),\quad T_m(r)=\sum_{j=1}^m r^j/j.
$$
The quotient uses any mod-$p^2$ representative of the pole term; $1/2$
is modular at the indicated precision. At $e=1$ add one because the
normalized constant is $p$. If $U_p(m)\neq0$, the degree-one orbit
contributes exactly one to the valuation of $\operatorname{Res}(S_n,A)$;
all other orbits contribute zero. As
$\operatorname{disc}F_n=(-1)^{n(n-1)/2}n\operatorname{Res}(S_n,F_n)$
and $p\nmid n$, the full valuation is $1-e(n-1)$, odd whenever $n$ is
odd. No deeper valuation is inferred when $U_p(m)=0$.

## Short-gap anti-concentration

In any field of characteristic $p$, for $r\neq0$ and $1\le h<p$,
equality $T_{m+h}(r)=T_m(r)$ with $0\le m<m+h<p$ implies
$$
 \sum_{j=1}^h\frac{r^j}{m+j}=0.
$$
The cleared numerator is a polynomial of degree at most $h-1$, not
zero: evaluate at the pole $m=-j$, where exactly one nonzero summand
remains. Thus there are at most $h-1$ such starts, independently of $r$.
Take any interval of $L$ consecutive digits in $[0,p-1]$ and sort the
members of one level set. For any $1\le H\le L$, at most $H(H-1)/2$ gaps
are at most $H$; at most $\lfloor(L-1)/H\rfloor$ are larger by
telescoping. The level size is at most
$1+\lfloor(L-1)/H\rfloor+H(H-1)/2=O(L^{2/3})$ at
$H=\max(1,\lfloor L^{1/3}\rfloor)$. The unweighted small-gap argument is
known for classical harmonic sums; compare
[Wu–Chen, JNT 175](https://www.sciencedirect.com/science/article/pii/S0022314X17300252).
Here it is used for geometric weights and the varying actual
pole-correction level. In particular, $U_p$ has $O(p^{2/3})$ zero digits.

## Synchronizing the primes

Write $P=N^{1/e}=(1+o(1))(\log N)^4$. The interval
$[(3N/5)^{1/e},(7N/10)^{1/e}]$ has length asymptotic to
$P\log(7/6)/e$, larger than $P^{7/10}$ for large $N$. Apply the
short-interval progression theorem of
[Timofeev, Math. USSR-Izv. 30 (1988)](https://www.mathnet.ru/eng/im/v51/i2/p341)
at fixed modulus 8; for the pointwise range see also the precise citation
in [Koukoulopoulos, Eq. (1.1)](https://arxiv.org/pdf/1405.6592).
Prime powers of exponent at least 2 contribute
$O(P^{1/2}\log^2 P)$, negligible. There are
$\gg P/(e\log P)\asymp(\log N)^3$ primes $3\bmod8$ in the pocket.
Select any $R$ of them. Their leading digit is exactly 2 throughout
the Q3 block. This prime count is unconditional and not inferred from
the finite panels.

For each selected $p$ put
$$
 a_p=\prod_{q^j\parallel d_p}q^{\lceil j/2\rceil},\qquad
 D=\operatorname{lcm}_p a_p\le\prod_p p\le N^{R/e}\le N^{1/4}.
$$
Use roots $s\equiv D\pmod{2D}$ in $I=[\sqrt{3N/2},\sqrt{7N/4})$.
Then $d_p\mid s^2$ for every $p$. Also $p\nmid D$: each
$a_{p'}\mid p'-1$, and $p'-1<2p$ in the pocket, so $p'-1$
cannot be a positive multiple of the odd prime $p$.

The lattice has $|I|/(2D)+O(1)\asymp\sqrt N/D$ points. For each selected
$p$, the points with $p\mid s$ number at most $|I|/(2Dp)+1$.
Each specified $m$ cuts out an interval of length
at most $p^{e-1}/(2\sqrt{3N/2})=O(\sqrt N/p)$ since it is an interval
of length $p^{e-1}$ in $s^2$. The lattice count there is
$O(\sqrt N/(Dp)+1)$. Multiply this by the number of bad digits and
sum the losses. Relative to $\sqrt N/D$, they are
$$
 O(RP^{-1/3})+O(RP^{2/3}D/\sqrt N)=o(1).
$$
This proves the blockwise theorem with a common prime set. The first
term is $O((\log N)^{-1/3}/\log\log N)$. For fixed $0<\delta<1/2$,
using $R=\lfloor(1/2-\delta)e\rfloor$ gives
$\gg_\delta N^\delta$ witness degrees with more primes.

## The same primes work in short root windows

For a subinterval $J\subset I$ of length $W$, the digits it intersects
are consecutive, at most $L_p\ll 1+pW/\sqrt N$. The short-gap theorem
within those digits bounds the bad digit count by $O(L_p^{2/3})$.
If $pD\le\sqrt N$, the rounding loss per bad interval is already
bounded by $O(\sqrt N/(Dp))$. When $pW/\sqrt N\to\infty$, the excluded
fraction on the common lattice is
$$
 O\!\left(R(PW/\sqrt N)^{-1/3}\right)+O(R/P+RD/W).
$$
This is uniform in the position of $J$. With the specified $e,R$, the
same primes certify at least $cN^{1/4}/\sqrt{\log N}$ degrees in every
root subinterval of length at least $\sqrt N/\sqrt{\log N}$. More
generally, take $e=\lfloor\log N/(C\log\log N)\rfloor$ with $C>A+3$
and the same ratio $R/e$ for windows of length $\sqrt N/(\log N)^A$.

For any fixed integer $R\ge1$, take $e=2(R+1)$ instead. The pocket
has fixed relative width and $pD\le P^{R+1}=\sqrt N$. For any fixed
$0<\varepsilon<1/e$, every root subinterval of length at least
$N^{1/2-1/e+\varepsilon}$ contains $\gg_{R,\varepsilon}N^\varepsilon$
degrees with the same $R$ witnesses.

## Exact twelve-prime panel

At $K=493$ and common depth 30, the primes are 87211, 87187, 87251,
87427, 87011, 87083, 87107, 87179, 87299, 87323, 87403 and 87443.
The common lattice contains 2,622,508,718,063,916,438,163,021,562
odd roots. The exact union bound discards at most
659,272,893,337,263,845,963,537, leaving at least
**2,621,849,445,170,579,174,317,058,025** degrees with twelve actual odd
full valuations. The first listed witness root is
195857208665606465951932438564761240733323882809025756814199338720770616425.
At all twelve primes, independent Horner evaluation on the reindexed
polynomial with a Newton lift matches the prefix method and returns
a nonzero divided value. This is a finite certificate, not a
verification of the asymptotic threshold.

Replay:

    python3 Yamamura/Research/check_moving_band_odd_sieve.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Python 3.12.16 / SymPy 1.14.0: 24,732 short-gap and distribution
controls, 23 independent original-polynomial lift checks, and the
12-prime panel with two exact methods. Lean/Mathlib 4.36: the
nonzero simple-pole numerator, the degree/root bound, gap arithmetic,
parity, synchronized band and twelve anchor digits. The analytic
prime theorem and the local and lattice linkage are written proofs,
not a Lean endpoint. First unresolved obligation: handle each
prescribed Q3 square, rather than squares on the selected lattice.
In particular a prime-square degree $n=q^2$ with $q>\max p$
cannot use one of these odd valuation certificates: then
$1<d_p<p<q$ cannot divide $q^2$. The same local unit might still
be nonsquare; that is a separate moving-sign problem.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.MovingBandOddSieve` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,198 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.MovingBandOddSieve` compiles under Lean 4.36 and is kernel-checked: the cleared rational-sum degree/root bound `gap_roots_bound`, gap budgets, band/valuation parity, and the 12 anchor digits behind the synchronized moving-prime blockwise theorem. Registered as graph node `moving-band-odd-sieve-input`. The analytic prime theorem and full local linkage remain unformalized.
