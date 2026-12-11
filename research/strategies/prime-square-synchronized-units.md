# Shared angular witnesses on prime-square degrees in every large Q3 block

Target/exploration, refs #1, #202, #592, #597, #601–603. This is distinct
from #602's odd-valuation progression: its common torsion requirement is
impossible for prime square roots larger than the probe primes. Here all
witnesses are **nonzero nonsquare units of the full discriminant**, with
even valuations.

## Blockwise theorem

For every fixed $\varepsilon>0$, there are constants
$c_\varepsilon,C_\varepsilon>0$ such that, for all sufficiently large
$N=2^K$, one can choose at least $c_\varepsilon\log N/\log\log N$
distinct primes $p=(1+o(1))(\log N)^4$ and at least
$C_\varepsilon N^{1/2-\varepsilon}/\log N$ **prime** roots $q$ with
$q^2\in[3N/2,7N/4)$ so that every chosen $p$ witnesses
$\operatorname{disc}(F_{q^2})\notin(\mathbb Q_p)^2$ for every chosen
$q$. The same statement (constants depending also on the root
interval's relative length) holds in every prescribed root
subinterval of length at least $c\sqrt N$ for any fixed $c>0$,
with a shared set across those subintervals. The theorem is
unconditional. It does not cover every prime root.

There is also an exact opposite progression: the same set of probes
is locally square on at least this many *other* prime-square degrees.
This is an obstruction to treating the shared panel as a pointwise
selector, not a counterexample to Yamamura's conjecture.

## Full Band-2 sign

For $p>5$, $p\equiv19\bmod40$, let $d=\operatorname{ord}_p(-2)$.
Quadratic reciprocity gives $(-2/p)=1$, and $(p-1)/2$ is odd, so
$d\mid(p-1)/2$ and $d$ is odd. In addition $(-5/p)=-1$ because
$p\equiv3\bmod4$ and $p\equiv-1\bmod5$. For $n=q^2$ with $q$ odd,
$p\nmid q$ and $2p^e\le n<3p^e$, put $A=p^e F_n$. The reduction is
$H_2(X)^{p^e}$, $H_2=X+X^2/2$. Indeed only $j=p^e$ and $j=2p^e$
have coefficient valuation exactly $-e$; the remaining coefficients
vanish after normalization modulo $p$. From $F'_n=S_n=(X^n-1)/(X-1)$,
the full normalized discriminant is
$$
 p^{e(n-1)}\operatorname{disc}(F_n)
 \equiv n\,\operatorname{Res}(S_n,H_2)
 = n(1/2)^{n-1} S_n(0) S_n(-2)\pmod p.
$$
The sign in the derivative-discriminant identity is positive since
$n\equiv1\bmod8$. Resultants commute with the reduction, and taking
the $p^e$-th power does not change the residue in $\mathbb F_p$.
If $q\equiv2\bmod d$, then $(-2)^{q^2}=(-2)^4=16$, so
$S_n(-2)=(16-1)/(-3)=-5$. Since $S_n(0)=1$ and
$n(1/2)^{n-1}=(q(1/2)^{(n-1)/2})^2$ is a nonzero square, the
normalized discriminant is a nonsquare unit. If $q\equiv1\bmod d$,
the same formula gives $S_n(-2)=1$ and the normalized discriminant
is a nonzero square. The exact valuation in both cases is
$-e(n-1)$, even, and Hensel's lemma gives the stated local square
classification. This argument is for the full rational
discriminant, not a proxy for any subset of conductors.

## Many probes while excluding an exceptional conductor

Take $e=\lfloor\log N/(4\log\log N)\rfloor$, $P=N^{1/e}$,
and use the pocket $[(3N/5)^{1/e},(7N/10)^{1/e}]$. The common
leading digit is 2 for every $n$ in the Q3 block. Write $U$ for the
pocket length; $U\sim P\log(7/6)/e$, longer than $P^{7/10}$.
The fixed and small varying moduli below fall in the pointwise
short-interval range of [Timofeev](https://www.mathnet.ru/eng/im/v51/i2/p341);
see the exact uniform bounds and attribution in
[Koukoulopoulos, Eq. (1.1)](https://arxiv.org/pdf/1405.6592).
In particular the weighted prime count in any reduced class modulo
$O(\log P)$ is $U/\varphi(\text{modulus})+O(U/(\log P)^4)$
uniformly in that range. The prime-power error, if starting from
$\Lambda$, is negligible.

Let $X=2\sqrt N$. Choose a small fixed $\eta>0$ and
$Y=X^{2\eta}$. Consider the possible exceptional conductor $Q_0\le Y$
of [Pintz, Lemma 2.1](https://arxiv.org/pdf/1005.4703). If it exists
choose one prime $\ell\mid Q_0$; otherwise there is no extra exclusion.
We can make $\ell\nmid D$, where $D$ will be the lcm of all selected
orders:
- If $\ell=2$, all orders are odd. If $\ell=5$, already $p\equiv-1\bmod5$.
- If $\ell\neq2,5$ and $\ell\le C\log P$ for a fixed large $C$,
  take simultaneously $p\equiv19\bmod40$ and $p\equiv-1\bmod\ell$.
  CRT gives a reduced class modulo $40\ell$. The preceding theorem
  supplies $\gg_C U/(\log P)^2$ primes, none with $\ell\mid p-1$.
- For $\ell>C\log P$ the number of integers $p\equiv1\bmod\ell$ in
  the pocket is at most $U/\ell+1$. For $C$ sufficiently large this
  discards less than half the $\gg U/\log P$ primes in the class
  $19\bmod40$.

This leaves more than $R=\lfloor\eta e/3\rfloor$ primes in every case.
Choose any $R$. Their common order modulus
$D=\operatorname{lcm}(d_p)\le\prod p\le N^{R/e}\le N^{\eta/3}$
is odd, in particular $\gcd(2,D)=\gcd(1,D)=1$, and if the exceptional
conductor exists it does not divide $D$.

## Primes in the two synchronized root classes

The key input is the fixed-modulus consequence **with relative
scale $X/D$ in the error**, not a naive application of
Siegel–Walfisz at a power-size modulus. Apply
[Pintz, Lemma 4.2](https://arxiv.org/pdf/1005.4703) with its $M=X$,
$Q=D$, $Y=X^{2\eta}$ and retain just the term indexed by 1 in the
averaged inequality. Its hypotheses hold: $D^2\le Y$;
$\exp(2\sqrt{\log X})\le Y\le X$ for large $X$; a prime factor of
the possible exceptional conductor was excluded from $D$; and
$X^{1/2}D^{-3}\exp(-\sqrt{\log X})\ge1$ if $\eta<1/6$.
It gives for all reduced classes $a\bmod D$ and all $x\le X$
$$
 \left|\theta(x;D,a)-x/\varphi(D)\right|
 \le C_1(X/D)\exp(-c_2/(2\eta)).
$$
For a root subinterval of length at least $c\sqrt N$, choose $\eta$
small enough so twice the error is less than half its main term.
Choose also $\eta/3<\varepsilon$. There are then
$\gg_c X/(D\log X)\gg_{c,\varepsilon}N^{1/2-\varepsilon}/\log N$
primes in each of the classes $2$ and $1\bmod D$. They exceed all
probe primes for large $N$. The exact local formula proves the
contrasting assertions in the two classes. In particular treating
exceptional zeros as absent without selecting the witness panel is
unnecessary.

For a logarithmically shorter root window of length at least
\(X/(\log X)^A\), the same argument uses
\(Y=\exp(2\eta\log X/\log\log X)\) and
\(R=\lfloor\eta e/(3\log\log X)\rfloor\). The relative exponential
error in the lemma then becomes \((\log X)^{-c_2/(2\eta)}\).
Choose \(\eta\) so this beats \((\log X)^{-A}\). One common panel
of order \(\log N/(\log\log N)^2\) then works in every such window,
with \(\gg |J|/(\varphi(D)\log X)\) roots in each class; the
exceptional-conductor exclusion is unchanged.

## Finite reproducibility and limitations

In the block $K=920$, one common twelve-prime panel certifies three
139-digit prime roots at depth 48 and has an explicit 139-digit
prime root with all twelve local squareclasses positive in the
same block. The alternative panel at $K=1062$, depth 52, certifies a
160-digit prime root while excluding 3 from every probe order.
The exact root and residue rows are emitted by the checker. Probe
primality is verified by trial division. Root primality uses a
simple independent certificate: if $F=2^t$ divides $q-1$,
$F^2>q$, and $a^{(q-1)/2}\equiv-1\bmod q$, then at every prime
factor $r$ of $q$, the order of $a\bmod r$ has the full 2-part of
$q-1$ (it divides $q-1$ but not $(q-1)/2$). Thus $F\mid r-1$;
no prime factor can be at most $\sqrt q$. This proves primality
without a probable-prime assumption.

The script checks the exact angular resultants in two ways on the
large anchors, using modular powering of the geometric polynomial
for the independent small-factor resultant. It also constructs the
original normalized polynomial for the dense control range. The
Lean module checks algebra for both signs, period transport,
the square factor, the two-power primality criterion and the actual
primality of the first anchor in each block. The analytic
short-interval progression and resultant linkage are written proofs,
not a formal endpoint.

Replay:

    python3 Yamamura/Research/check_prime_square_synchronized_units.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First unresolved obligation: force at least one negative sign at
some witness prime (or an odd full valuation) for each prescribed
prime root, which one imposed progression cannot do.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PrimeSquareSynchronizedUnits` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,206 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.PrimeSquareSynchronizedUnits` compiles under Lean 4.36 and is kernel-checked: period transport, geometric negative/positive unit signs, square scaling, checked large primalities, and anchor arithmetic behind the synchronized prime-square moving panels. Registered as graph node `prime-square-synchronized-units-input`. The analytic prime distribution and discriminant linkage remain unformalized.
