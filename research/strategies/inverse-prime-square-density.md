# Inverse pairing gives half-density in every large strict Q3 block

Refs #1, #202, #573, #581, #602–605. Exploration; fixed target,
result, proof graph, workflow, toolchain and verifier unchanged.

## Statements

Let $N=2^K$, and write $I_N=[\sqrt{3N/2},\sqrt{7N/4})$.
Unconditionally, **in every sufficiently large block**, one
Band-2 prime certifies the nonsquareness of the full rational
discriminant on at least a $1/2-o(1)$ fraction of the prime-square
degrees in the block. The same holds uniformly in all root
subintervals of length at least $\sqrt N/(\log N)^A$ for any fixed
$A>0$, with one probe for the whole block. The corresponding
statement for **all odd square roots** holds on much shorter
subintervals: length at least $(\log N)^{11+\epsilon}$ for any fixed
$\epsilon>0$. The selected prime is allowed to move with the block.

Separately, a concrete panel of 1,024 primes with pairwise coprime
prime periods has a simultaneous Band-2 phase on a set of dyadic
blocks with bounded gaps. Along those blocks its **exact limiting
failure fraction on prime roots** is $2^{-1024}$, and its limiting
upper bound on failures among all odd roots is less than
$1.001\cdot 2^{-1024}$. In the explicit seed block $K=25$, every one
of the 284 odd square degrees, prime-root or composite-root, has
an exact angular witness. The almost-all recurring result is not
the every-block half-density result, and neither covers all roots
in every block.

## Pairing the actual full discriminant

Suppose $p>3$, $p\equiv3\bmod8$, $n=s^2$ with $s$ odd and
$p\nmid s$, and $2p^e\le n<3p^e$. Write $r=-2$ in $\mathbb F_p$,
$d=\operatorname{ord}_p(r)$, and $S_n=(X^n-1)/(X-1)$.
As in #604, the reduction of $p^eF_n$ is
$(X+X^2/2)^{p^e}$, and $F'_n=S_n$. Resultant reciprocity
and evaluation at 0 and $r$ give
$$
 p^{e(n-1)}\operatorname{disc}(F_n)
 \equiv n(1/2)^{n-1} S_n(r)
 = \left(s(1/2)^{(n-1)/2}\right)^2\,\frac{r^{s^2}-1}{r-1}
 \pmod p .
$$
The sign from the discriminant identity is positive, because
$n\equiv1\bmod8$. The displayed scaling factor is a nonzero square
and $e(n-1)$ is even. Thus when the residue is nonzero its
quadratic character exactly tests the full local discriminant.

Let $d$ have all prime factors $1\bmod4$. Then choose an integer
$i$ with $i^2\equiv-1\bmod d$ (Fermat's theorem on the cyclic
group of each prime field, Hensel lifting, and CRT). The substitution
$s\mapsto is\bmod d$ is a permutation preserving the unit residues,
and takes $r^{s^2}$ to its inverse. Since $r=-2$ is a square at
$p=3\bmod8$, for $x=r^{s^2}$ the relation
$$
 \frac{x^{-1}-1}{r-1}
   =(-1)x^{-1}\frac{x-1}{r-1}
$$
negates the quadratic character: $-1$ is a nonsquare, while
$x^{-1}$ is a square. The zero residues are precisely
$d\mid s^2$. In particular, **exactly half of
$(\mathbb Z/d\mathbb Z)^\times$** give a negative unit. More
generally let $\rho(d)=\prod_{\ell^a\parallel d}\ell^{\lceil a/2\rceil}$.
Among **all** $d$ residues, the negative count is
$(d-d/\rho(d))/2$, because zero means $\rho(d)\mid s$. No
equidistribution of a discrete logarithm is assumed.

## A suitable moving prime in every large block

Fix $C>11$ and
$e=\lfloor\log N/(C\log\log N)\rfloor$, $P=N^{1/e}$.
Choose $p$ in $[(3N/5)^{1/e},(7N/10)^{1/e}]$; then $2p^e\le n<3p^e$
for every degree in the block. This packet has length asymptotic
to $P\log(7/6)/e$, and $P=(1+o(1))(\log N)^C$.
It therefore contains a subinterval of length $x^\theta$ with
$x\sim P$ and $10/11<\theta<1-1/C$.

Apply [Matomäki, Acta Arith. 128 (2007), 193–200, Theorem 1 and Eq. (2)](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Primesm2n2p1.pdf).
The lower bound there applies in the set $p\equiv3\bmod8$ with no
prime factor $3\bmod4$ in $p-1$; this is the precise set sieved in
Eq. (2). For the application only existence is needed. For such a
prime, $d$ is odd (the order of the square $-2$ divides
$(p-1)/2$), and its primes are all $1\bmod4$. Thus the exact
character pairing applies. The use of $C>11$ is essential for
this particular short-prime theorem; the smaller polylogarithmic
pocket in #604 does not imply the same conclusion.

For prime $s$ in the block we have $s>p,d$ once $N$ is large.
The modulus $d$ is at most $(\log N)^{C+o(1)}$. Siegel–Walfisz
(e.g. [Koukoulopoulos, PNT in AP](https://dms.umontreal.ca/~koukoulo/documents/publications/pnt.pdf))
equidistributes the primes in those reduced classes with
arbitrary inverse logarithmic saving. Summing at most $d$ classes
and taking a difference of endpoints, uniformly even for root
windows $\sqrt N/(\log N)^A$, gives $1/2+o(1)$ as the fraction
certified by this one prime. This is a lower bound on the fraction
whose discriminant is nonsquare, because other primes can also
certify the positive half.

For all odd roots, the lattice is uniform modulo odd $d$ with
total rounding error $O(d)$ in a window of length $W$.
Also $p\mid s$ removes $O(W/p+1)$ roots. Since
$p\mid((-2)^d-1)$, $d\ge\log_2(p-1)$, so
$1/\rho(d)\le1/\sqrt d=o(1)$. The fraction certified is
$1/2+O(1/\sqrt d+d/W+1/p+1/W)$. For the claimed short window,
pick $11<C<11+\epsilon$. Its length then dominates $d$.

## Explicit independent panel and recurrence

In the $K=25$ pocket take the first 1,024 primes $p\equiv3\bmod8$
for which $d=(p-1)/2$ is prime. Here $d\equiv1\bmod4$ and the
order of $r$ is exactly $d$ (it divides $d$ and $r\ne1$).
The finite script generates the panel and independently verifies
both prime lists by trial division, plus a root of $-1$ in each
modulus. No infinitude of Sophie Germain primes is used.
The sets of probe primes and period primes are disjoint and each
has no repeats. Every probe is in $[3N/5,7N/10]$.

At $K=25$ the vector of mantissas $2^K/p_i^{\lfloor\log_{p_i}2^K\rfloor}$
lies strictly inside the common band window $(4/3,12/7)$.
On the compact torus of phases $\{K\log_{p_i}2\}$, take a
neighborhood of the seed vector still inside the window.
Returns of the rotation to this neighborhood have bounded
gaps: on the closure of the cyclic orbit the rotation has
dense forward orbit from each point, so finitely many inverse
translates of the neighborhood cover the compact closure.
No assertion of rational independence of reciprocal logarithms
is required. At all returned $K$, the same primes have Band 2
throughout $[3\cdot2^K/2,7\cdot2^K/4)$, even though their
depths may differ.

For sufficiently large prime roots, all period coordinates are
units. On each, exactly half the residues have each sign.
CRT yields exactly $2^{-1024}$ of reduced residue classes
having all positive signs. The modulus is huge but **fixed**,
so ordinary fixed-modulus prime equidistribution gives the same
limiting fraction in those blocks. For odd integer roots classify
$p_i\mid s$, $d_i\mid s$, or positive as a *failure of this panel
test*, without claiming that the remaining local discriminants
are square at ramified or zero probes. For the $i$-th test this
has exact residue fraction
$$
 B_i=1/p_i+(1-1/p_i)(d_i+1)/(2d_i).
$$
The moduli $p_id_i$ are pairwise coprime and odd, so the limiting
fraction not certified is at most $\prod_i B_i$. Since every
$p_i>20,000,000$ and $d_i>10,000,000$, this is bounded by
$2^{-1024}\exp(1024(1/20{,}000{,}000+1/10{,}000{,}000))
 <1.001\cdot2^{-1024}$.

The checker also tests every one of the 284 odd roots from
7095 to 7661 in the seed block. A list of eight of the panel
primes suffices there, with an independent small-degree modular
resultant for every certified degree. The interval and modular
sign conditions for all 284 are checked in Lean. Lean checks the
abstract sign inversion, the exact equality of opposite fibers,
period arithmetic and the finite certificates. The analytic
prime-pocket result, local-resultant linkage and torus recurrence
are written proofs, not a Lean proof of the target.

Replay:

    python3 Yamamura/Research/check_inverse_prime_square_density.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First unresolved obligation: handle the actual positive half for
a single moving probe in an arbitrary prescribed block, or find
a proof that the selected prime order panels can avoid their
joint positive classes for a prescribed root. The recurrent result
deliberately leaves exact CRT failure classes, and #573 precludes a
fixed finite bank from settling all blocks.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.InversePrimeSquareDensity` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,216 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.InversePrimeSquareDensity` compiles under Lean 4.36 and is kernel-checked: sign inversion, opposite angular units, exact opposite-fiber counting `balanced_counts`, period arithmetic, and the eight witness primes covering all 284 seed degrees of the K=25 block. Registered as graph node `inverse-prime-square-density-input`. The full resultant linkage, analytic selection, and torus recurrence remain unformalized.
