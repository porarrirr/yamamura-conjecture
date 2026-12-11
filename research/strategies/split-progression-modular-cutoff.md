# Split-progression modular certificate at the strict-Q3 degree 83²

Exploration for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
using the order jump cut #660 and the synchronized moment certificates
in #674. Not a universal prime selector. The fixed target, route and
proof graph are unchanged.

## Result and why the computation is smaller

At $N=83^2=6889$, four named primes have odd full discriminant
valuation: 167, 997, 2657, and 978239. The first three come only from
the conductor-83 packet and the fourth only from the conductor-6889
packet. In addition a prime **greater than $10^9$** has odd
*full* valuation, with the extra restriction $p\equiv167\bmod498$.
The identity of that fifth prime is not asserted.
Unlike an exact whole-norm strip, the latter proof uses a sparse
support scan and one modular Legendre test, never forming the large
integer norms or factoring them. This proves an actual odd valuation,
not merely a local angular signature at a trial prime. The two
packets also have rank two in their parity vectors beyond $10^9$.

## Congruence mask for possible odd valuation

Write $q=83$, $r=41$, $N=q^2$, $L=\operatorname{lcm}(1,\ldots,N)$,
$A=LF_N$, and $N_0,N_1$ for the absolute norms of $A$ in the conductor
$q,q^2$ fields. Because $F'_N=(X^N-1)/(X-1)$ and $N\equiv1\bmod4$,
the discriminant is $N L^{-(N-1)}N_0N_1$. The prefactor is a rational
square. At $p\ne q$ each norm valuation is a sum of valuations in
unramified extensions, weighted by $f=\operatorname{ord}_{q^j}(p)$.
In particular $f$ even contributes no odd valuation. At $p=q$ the
reduction of $q^2 F_N$ is $X^N$, and both packet norms are $q$-units.

At the upper conductor an order divisible by $q$ cannot contribute
even a zero. For this case the Frobenius group contains the kernel of
reduction to conductor $q$. If $x$ has order $q^2$ and $y=x^q$, its
degree over $\mathbf F_p(y)$ is therefore $q$, and the powers through
$x^{q-1}$ are independent. For $p\le N$, put
$a=\lfloor\log_p N\rfloor$ and $b=\lfloor N/p^a\rfloor$. The leading
reduction of $p^a F_N$ is $L_b(X)^{p^a}$, where
$L_b(X)=\sum_{i=1}^{b}X^i/i$. Since $b<p$ and $N\ge bp^a>b^2$,
its degree after removing Frobenius is $b<q$. It cannot vanish at
$x$. For $p>N$, decompose the actual $F_N$ into $q$ residue
coefficients in $y$. If $F_N(x)=0$, the independence forces each
coefficient to vanish at $y$. Also $F'_N(x)=0$, so each derivative
vanishes there, by multiplying the derivative equation by $x$ and
using those same coefficient zeros. For residues $i=1,\ldots,q-1$
these polynomials have coefficient at $y^j$ equal to $1/(qj+i)$
for $j=0,\ldots,q-1$. Their first $q-1$ columns form a nonsingular
Cauchy matrix, since $p>N$. Thus there are $q-1$ independent
polynomials of degree at most $q-1$ divisible by $(Y-y)^2$, a
contradiction. This is the order-jump mechanism of #660.

The remaining odd orders in either packet are 1 and 41 because
$q-1=2r$, $r$ prime. The pinned exact #674 order-41 moment ideals
have index one in both packets for this degree. In detail, whenever
the Frobenius group contains the subgroup $H$ of order 41, a zero of
$A$ in the residue field makes both relative moments
$\operatorname{Tr}_H(A)$ and $\operatorname{Tr}_H(xA)$ vanish at the
same place. The two upper rational moment norms are coprime. In
the lower packet their gcd is 3 but their *same-place ideal* index is
one; the direct nonsingular reduction at 3 also suffices for this
particular exception. The replay recomputes both certificates.
Therefore every prime of odd valuation in the lower packet lies in
$p=1\bmod83$, and every such prime in the upper packet lies in
$p=1\bmod6889$. This is a parity mask and does not assume that
the even-order sectors are empty.

## Complete finite scan and lift

There are 619,736 lower and 7,551 upper split primes through $10^9$.
A shorter replay through $N^2=47458321$ uses respectively 34,802 and 424.
The segmented progression sieve enumerates $p=1+2dk$, $d=q$ or $N$:
for each prime $\ell\le\sqrt T$ not dividing $2d$, mark
$k\equiv-(2d)^{-1}\bmod\ell$ starting at $1+2dk\ge\ell^2$.
If $\ell\mid2d$ there is nothing to mark. This is an exact
Eratosthenes sieve, not probable-prime filtering. For the lower
packet a C++ evaluator folds coefficients modulo $X^q-1$ and
checks every nonidentity $q$-torsion point. For the upper packet
use a finite-field gcd against $\Phi_{q^2}$. Both use normalized
leading coefficients below degree and the actual constant-one
polynomial above. All zeros in the entire two scans are:

| packet | rational prime | unique residue root | first lift digit |
|---|---:|---:|---:|
| lower | 167 | 147 | 55 |
| lower | 997 | 798 | 996 |
| lower | 2657 | 2655 | 224 |
| upper | 978239 | 469002 | 803435 |

There is an independent optional upper evaluator which avoids a
gcd altogether. At a split prime let $\zeta$ have order $N$,
$u=(N+1)/2$, and fold the normalized coefficients modulo
$X^N-1$ to $a_j$, $0\le j<N$. Form the cyclic convolution of
$a_j\zeta^{u j^2}$ with $\zeta^{-u j^2}$ in $\mathbf F_p$.
Its coefficient at $k$, multiplied by $\zeta^{u k^2}$, is
$F_N(\zeta^k)$, by $jk=u(j^2+k^2-(j-k)^2)\bmod N$.
Read only the indices not divisible by $q$. This is exact
finite-field Bluestein summation, and the checker compares it
against literal evaluations in 20 small controls.

The other packet is regular at each of these primes. At each
root evaluate $p^aF_N$ at its Teichmüller lift modulo $p^2$, with
$a=0$ above degree. The displayed digits are the values after
dividing by $p$, checked both by evaluating every term and by
grouping by the conductor. Each is nonzero, so the odd valuation
is exactly one for the normalized packet. Normalizing does not
change parity, since each conductor degree is even.

## Certify large odd support without computing the big norms

Let $S=167\cdot997\cdot2657\cdot978239$ and
$D=N_0N_1/S$. The exhaustive masked scan proves that *all* primes
at or below the cutoff have even valuation in $D$. At the small
auxiliary prime 3, the two normalized packet resultants are both
1 modulo 3. Integer clearing does not change their squareclasses:
each degree is even, so the surviving scalar is a square.
Consequently $D=2\bmod3$ since $S=2\bmod3$. This is not a square;
a prime $p\equiv2\bmod3$ must have odd valuation in $D$, because
otherwise the prime factorization of $D$ would multiply to 1 modulo
3. It lies above the cutoff and is also odd in the actual rational
discriminant. The split-progression masks in both packets imply
$p\equiv1\bmod83$, so the two congruences and oddness give
$p\equiv167\bmod498$. If the two
packets share a prime outside the scan this argument automatically
uses their *sum* of valuations and is not affected by cancellation.

In fact the two packet parity vectors above the cutoff have rank
two. Put $D_0=N_0/(167\cdot997\cdot2657)$ and
$D_1=N_1/978239$. At 3 the normalized residual units are
$(1,2)$, and at 11 they are $(10,9)$: the two original packet
units at 11 are both 4, then divide by 7 and 9, respectively.
The possible unit scaling from $L$ is a square in each packet,
so the actual character rows are
$$
\begin{array}{c|cc}
 & D_0 & D_1\\\hline
3 & + & -\\
11 & - & +
\end{array}
$$
Both parity vectors are then nonzero, and they cannot be equal.
All their odd coordinates are above $10^9$, so at least two
distinct primes above this bound have odd valuation in one or
both packets. The argument with 3 proves that at least one
has odd valuation in the full product, and guarantees an odd
upper-packet prime $p\equiv27557\bmod41334$ above the bound.
The two named congruence conclusions may refer to the same
prime. Rank two does **not** imply a private prime in each
packet above the cutoff.

There is also a general source for this particular auxiliary test.
For every odd-square degree $N>1$ prime to 3, the full cleared
resultant is 1 modulo 3. The leading base-3 band is either $X$
or $X(1-X)$. Their resultant on the nonidentity $N$-torsion is 1
or $N$, respectively, since the product of the roots is 1 and
$S_N(1)=N$. Both residues equal 1 modulo 3. Thus the actual
odd-valuation primes $p\equiv2\bmod3$ occur in even number:
finding an odd count below a rigorous cutoff forces another such
prime beyond it. The formula does not by itself force the first
prime to exist at a new degree.

The general version works with any exact parity mask, any cutoff,
and any auxiliary prime showing a nonsquare residual after
removing the known small odd-valuation primes. No exact integer
resultant or global factorization is required.

## Character-directed extension from one to ten billion

The mod-3 argument needs only primes $p\equiv2\bmod3$.
In the interval $(10^9,10^{10}]$, an exact block-product gcd
sieve of the much smaller lower norm (816,773 bits) finds no
divisor among all 4,929,044 additional lower split primes.
For the upper packet do not compute its norm or scan the
other mod-3 class. Among the 29,710 additional upper split
primes $p\equiv2\bmod3$, the exact cyclic DFT finds no
primitive critical zero. Thus the odd full prime congruent to
167 modulo 498 actually exceeds $10^{10}$. The odd upper prime
in the class 27557 modulo 41334 likewise exceeds $10^{10}$.

The two parity vectors above $10^{10}$ are still independent.
The lower one is unchanged from above $10^9$, with characters
$(+,-)$ at $(3,11)$. The upper one remains negative at 3;
any odd primes dropped from its interval lie in the positive
mod-3 class. This proves at least two distinct primes beyond
$10^{10}$ with odd valuation in at least one packet. It does
not prove all odd upper valuations are absent from that
interval, and does not assert two odd valuations of the full
discriminant beyond $10^{10}$. After the main replay,

    python3 Yamamura/Research/check_q83_congruence_tail.py --sieve /tmp/yam-split-sieve

The separate upper tail DFT run took 407.24 seconds. The main
certificate through one billion does not require this optional
extension or the exact lower norm.

## Three ramified families from the named lower witnesses

For $p=167,997,2657$, the original normalization exponent is $a=1$,
the unique leading zero is split, and $L_b(1)\ne0$ (respectively
26, 152, and 1330 modulo their primes). Consider
$N'=N p^{2j}$, $j\ge1$. On the Teichmüller lift $z$ of the
unique tame zero, the terms with index not divisible by $p^{2j}$
vanish modulo $p^2$ after multiplying by $p^{1+2j}$. On the others
use $z^p=z$ and change the index by $p^{2j}$. The old normalized
constant $p$ has disappeared, so the first lift digits are now
54, 995, and 223, still nonzero. For any $\xi$ of order dividing
$p^{2j}$, the value at $z\xi$ has this same leading digit:
the surviving exponents are divisible by $p^{2j}$, and the
remaining coefficients already have valuation at least two.
There are exactly $p^{2j}$ such critical points, all of valuation
one; other tame packets, including the tame identity, give only
units after normalization. Thus the full discriminant valuation
is odd at each specified $p$ throughout its own ramified tower.
Each tower meets strict Q3 infinitely often by the irrational
rotation $2\log_2 p$. There is no analogous assertion here for
the above-degree prime 978239, whose original constant is 1
rather than $p$.

## Infinitely many strict-Q3 squares with all three witnesses at once

The three separate ramified towers can be synchronized, without
assuming rational independence of reciprocals of logarithms.
Let $p_i=167,997,2657$, with leading bands $b_i=41,6,2$.
Set $M_i=\operatorname{lcm}_{1\le f\le b_i}(p_i^f-1)$,
$M=\operatorname{lcm}_i M_i$, and $P=p_1p_2p_3$.
The nine finite gates $\gcd(p_j,M_i)=1$ hold (including the
trivial self-gates); Lean and the exact script check all exponents
in the stated ranges. Take $t=P u$ with $u\equiv1\bmod PM$.
Here $t$ is odd because $M$ is even. Then $v_{p_i}(t)=1$ and $t/p_i$ is coprime to $M_i$.
At $n=N t^2$, the tame part at $p_i$ is $N(t/p_i)^2$.
Every nonzero root of $L_{b_i}$ has degree at most $b_i$ and
order dividing $M_i$. Since the tamely added factor $(t/p_i)^2$
is coprime to $M_i$, divisibility by any such order is unchanged.
This preserves exactly the seed's eligible leading roots.

Choose $\delta>0$ with
$2\delta<\min(\log((N+1)/N),\log((7\cdot 2^{12}/4)/N))$.
Simultaneous Dirichlet approximation (or a direct box
pigeonhole argument) gives arbitrarily large real $y$ within
$\delta/4$ of integer multiples $k_i\log p_i$ and $K\log 2$
simultaneously. Indeed take integers approximating the
corresponding fractional parts to arbitrarily small precision;
either the integers are unbounded or one is an exact common
return and its multiples suffice. Round
$\exp((y+\delta)/2)/P$ to a positive $u\equiv1\bmod PM$.
For sufficiently large $y$ the resulting
$2\log t$ differs from $y+\delta$ by less than $\delta/4$.
Thus $\lfloor n/p_i^{k_i}\rfloor=N$ for every $i$, and
$n/2^K$ lies between $N$ and $N\exp(2\delta)$, so $n$ lies in
strict Q3. Also $k_i\ge2$ eventually.

At $p_i$ the normalization exponent is $k_i+1$. Modulo $p_i^2$
only indices divisible by $p_i^{k_i}$ need be kept, and they
reindex through the original degree $N$. At the unique eligible
split tame root the Teichmüller lift is fixed under $p_i$-powering,
so the same shifted nonzero digit $54,995,223$ occurs
respectively. Wild roots have order dividing $p_i^2$ and
are invisible at these indices. Thus exactly $p_i^2$ critical
points have normalized valuation one, all others being units.
The original discriminant valuation is
$2-(k_i+1)(n-1)+p_i^2$, odd at each $p_i$.
This gives infinitely many actual strict-Q3 odd squares with all
three specified odd-valuation primes, in contrast to lifting
one $p_i$ at a time.

## Replay and boundary

    git fetch https://github.com/porarrirr/yamamura-conjecture.git 5f082b8eb5022dcbf618ec52028458c8aea58100
    git show FETCH_HEAD:Yamamura/Research/check_cyclic_period_ideal.py >/tmp/yam83-ideals.py
    g++ -O3 -std=c++17 Yamamura/Research/sieve_split_prime_progression.cpp -o /tmp/yam-split-sieve
    python3 Yamamura/Research/check_split_progression_strip.py --ideal /tmp/yam83-ideals.py --sieve /tmp/yam-split-sieve
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Python 3.12.16, python-flint 0.9.0, SymPy 1.14.0, GCC 14.2.0.
Use --cutoff 47458321 for the shorter independent support replay, or
--skip-moment-replay if the pinned moment certificate was already run.
The alternative --upper-dft computes the upper roots by one cyclic
convolution per prime; the default is the separate gcd route.
Lean checks the progression arithmetic, parity cutoff, residual
nonsquareness and prime support modulo 3, the rank-two test, and anchor arithmetic. The cyclotomic
link, prime scan, and local digit arithmetic are separate proofs
and exact computations. The next obligation is to produce a
usable adaptive certificate for an arbitrary prescribed strict-Q3
odd square: arbitrary conductor factorizations have many more
odd-order sectors, and a small auxiliary negative character after
removing low support is not guaranteed by this example.
