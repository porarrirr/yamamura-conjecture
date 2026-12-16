# Enumerating the surviving roots of a finite Band-2 test

Paper algorithm for #870 and #871. Assume the analytic inputs of the
[adaptive sieve](adaptive-two-factor-band2.md), including (K), and the
[dense graph argument](dense-two-factor-band2.md). Then there is a
**deterministic** enumeration with bit cost
$\exp(O((\log\log T)^2))$ for the following problem.

* Input a positive integer $T$ in binary. Set $P=\operatorname{bitlength}(T)^{200}$.
* Output all odd integers $m\in[T,21T/20]$ having fewer than
  $\lfloor\sqrt P\rfloor$ different prime witnesses in $[P,2P]$.
  A witness means a prime $p\ge5$ with $2p^e\le m^2<3p^e$ for
  some integer $e\ge1$ and $3(2^{m^2}+1)$ nonsquare modulo $p$.

In particular one can obtain a list containing every residual root up
to $X$ with this bit bound in $X$, using $O(\log X)$ intervals (advance
the left endpoint to $\lfloor21T/20\rfloor+1$ and trim the last list).
This does not identify exactly which listed roots are residual. Witnesses
outside the finite bank may still exist. The cost is asymptotic and
the power $200$ makes the proposed bank impractical at ordinary scales.

## Integer construction of the search tree

Changing $P$ by the stated constant-factor rounding leaves the proofs
unchanged. In particular $\log T\asymp P^{1/200}$.
Let $L=\log P$ for the estimates, $l=\operatorname{bitlength}(P)$
for the algorithm. Use $J=l^3$ and the multiplier set in §1 of the
dense graph argument with $l$ replacing $L$ in the ranges for
$b,j$ and in $\Lambda$. This changes only absolute constants.
All rational power comparisons use integer powers.

Enumerate primes $p\ge5$ in $[P,2P]$ satisfying

$$
2p^e\le T^2,\qquad (21T)^2<1200p^e
$$

for some $e\ge1$. This pool includes every prime from the real windows
of the proof, so those endpoints need never be calculated. Each prime
works throughout the interval for the size conditions. Retain all
representations $p-1=hjrs$ with the stipulated multiplier and prime
ranges, simplicity of $r,s$, and divisibility of the order by $r,s$.
These tests use trial division and modular exponentiation. For instance,
when $r$ is simple check $2^{(p-1)/r}\not\equiv1\bmod p$.

Group by $h$ and dyadic bins $[R,2R),[S,2S)$ with power-of-two
endpoints. In each group keep one edge per pair $(r,s)$, choosing the
smallest available $p$ for ties. Choose a group maximizing $E/(RS)$
by cross multiplication, with any deterministic tie rule. The dense
graph argument gives $E/(RS)\gg L^{-2}$. Extra representations in
the larger pool cannot decrease this maximum. A prime cannot be used
on different edges within the chosen group, by uniqueness of $s$
and the bound $j<r$. All graph preprocessing costs $P^{O(1)}$ bit
operations. The loop over exponents stops as soon as $2p^e>T^2$.

For every class modulo $h\Lambda$ compute the tables and follow §4
of the adaptive sieve, now enumerating every possible record $(r,x)$
that passes the stated shrink test. At a node with fewer than half
the edges in small columns **also** produce the case R restrictions
for inputs with no passing record. The existence of some passing
value $x$ need not imply that a particular input takes that value.
Each node uses only $P^{O(1)}$ bit operations, even if the tables
are recomputed directly. There are $O(L)$ records along a path,
$P^{O(1)}$ choices per record and $h\Lambda=\exp(O(L^2))$ initial
classes. This bounds the whole tree by $\exp(O(L^2))$ nodes.
The case S restriction allows different missing columns for each input.

## Recovering integers from a terminal description

For a description we have $N\gg Z/L$ distinct primes $q\in[Z,2Z]$,
each with an allowed root set $A_q$ of cardinality at most
$D=\max(1,\max_q |A_q|)\ll ZP^{-0.01}$. A covered input meets at least
$N/2$ of these constraints. Here $Z=R$ or $S$, $\log Z\asymp L$.
The following argument is a special case of polynomial interpolation
for [Chinese remainder list decoding](https://people.csail.mit.edu/madhu/papers/2000/gss-conf.pdf).

Set $Q=\prod_q q$, $H=2T$, $k=8D$. Use the Chinese remainder theorem
on the lower coefficients to construct a monic polynomial $G$ of
degree $D$ with

$$
G(X)\equiv X^{D-|A_q|}\prod_{a\in A_q}(X-a)\pmod q,
$$

choosing the lower coefficients in $[0,Q)$. Form a rank $k$ lattice
with the following basis of polynomials of degree below $k$,

$$
QX^i\quad(0\le i<D),\qquad X^iG(X)\quad(0\le i<k-D).
$$

For the lattice coordinates multiply coefficient $i$ by $H^i$.
The matrix is triangular with determinant $Q^D H^{k(k-1)/2}$.
Every lattice polynomial $F$ satisfies $q\mid F(m)$ whenever
$m\bmod q\in A_q$.

Use [Lenstra–Lenstra–Lovász reduction and rational factorization](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf).
The first reduced vector corresponds to a nonzero $F$ satisfying
for $|m|\le H$

$$
|F(m)|\le\sqrt{k}\,2^{(k-1)/4}Q^{1/8}H^{(k-1)/2}
< Z^{N/2}
$$

for sufficiently large $T$. Indeed $\log Q\le N\log(2Z)$ and
$k\log(2H)=o(N\log Z)$ because $N\log Z/D\gg P^{0.01}$ and
$\log T\asymp P^{0.005}$. A covered input therefore has $F(m)=0$,
since the product of its satisfied primes divides $F(m)$ and is
at least $Z^{N/2}$. Factor over $\mathbb Q$, extract all integer
roots and retain only those in the requested range that pass the
original output test. Filter against **all** primes in $[P,2P]$,
including those not serving the whole interval. Sort and deduplicate.

The dimension and coefficient bit lengths are $P^{O(1)}$ since
$k,N=O(P)$ and the basis entries have $O(N\log P+k\log(2T))$ bits.
Lattice reduction, factorization and direct checks of all resulting
roots thus use $P^{O(1)}$ bit operations per description. In particular
$2^{m^2}$ is evaluated modulo each prime with a binary exponent.
This proves the claimed bit bound.

For an algorithm correct also below unknown analytic thresholds,
use direct enumeration if there is no graph, if $j<r$ fails on a
chosen edge, or if a terminal lacks enough constraints. Specifically
in case S require at least $2\lfloor\sqrt P\rfloor$ small columns.
In either case require $N>0$ and check
$\big(\sum_i |[X^i]F|H^i\big)^2<Z^N$ directly. If this fails, use
direct enumeration. The same norm estimate proves that these fallbacks
are unused for all sufficiently large $T$. The proof of coverage uses
only the recorded branches, exact residue tests and this last size
check. The analytic inputs are needed for the complexity bound.

## Small exact controls

Run `python3 Yamamura/Research/check_adaptive_recovery.py` with Python
3.12.16 and SymPy 1.14.0. This tests the terminal recovery step only.
For the 20 primes in $[101,199)$ and $0\le m\le12345$, take singleton
residues of 5 on the first ten and 23 on the others, clearing the first
0, 1, 7 or 10 sets. The fifth test uses residues of 5 and 11 on the
first ten and 23 and 30 elsewhere. All five use exact arithmetic and
compare with exhaustive enumeration. The expected lists are
$\{5,23\}$, then $\{23\}$ three times, and $\{5,11,23,30\}$.
These are synthetic residue sets, not Yamamura witness claims.
