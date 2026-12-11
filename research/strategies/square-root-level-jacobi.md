# Complete rational parity probes at the square-root splitting level

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
#422 (Jacobi tests on exact gcd-free factors), #687 (modular
rational parity), and #692 (Hilbert/Jacobi probes at the upper
conductor with a private singleton screen). The tests below
compute the **rational** parity of the actual full product
or of any selected union of cyclotomic conductors. They do
not identify a prime and do not assume singleton stationary
support. No target, endpoint, route or proof-graph changes.

## Exact norm residues with only square-root splitting

Let $s>1$ be odd, $n=s^2$, $L=\operatorname{lcm}(1,\ldots,n)$,
$A=L F_n$, $S_d=(X^d-1)/(X-1)$, and
$W_d=\operatorname{Res}(\Phi_d,A)$ for $d\mid n$, $d>1$.
The $W_d$ are positive integers, since the cyclotomic
roots here are nonreal conjugate pairs and the actual
harmonic values are nonzero. The full $W=\prod W_d$ has
the rational discriminant squareclass: the derivative is
$S_n$, $n$ is a square, and clearing the denominators
contributes the square $L^{n-1}$.

Take $t>0$ a multiple of $8s$, put
$C(t)=\Phi_s(-t)$, $R=\mathbb Z/C(t)\mathbb Z$, and
$r=-t$ in $R$. Then $C(t)>1$, $C(t)=1\bmod8$, and
every prime dividing $C(t)$ is prime to $s$. At each such
prime $r$ is a primitive $s$th root: reduction of $X^s-1$
is separable so its cyclotomic factors cannot share roots.
It follows that $r^s=1$ and $1-r^i$ is a unit in $R$ for
$0<i<s$. Notice that one is **not** assuming the primes of
$C(t)$ split at conductor $n$.

For **each** $d\mid n$ put $e=\gcd(d,s)$ and $h=d/e$.
Both $e,h$ divide $s$. Let $r_e=r^{s/e}$, $r_h=r^{s/h}$.
Every $d$th root lies in a binomial fiber
$X^h=y$, with $y$ ranging over the powers of $r_e$:
$$
 X^d-1=\prod_{j=0}^{e-1}(X^h-r_e^j).
$$
This is a polynomial identity over $R$ by the unit
differences of the $e$th roots. In the ring
$R[X]/(X^d-1)$ compute a single cyclic product
$$
 K(X)=\prod_{i=0}^{h-1} A(r_h^i X)\pmod{X^d-1}.
$$
It is fixed by $X\mapsto r_h X$. Its reduced coefficients
outside the exponents divisible by $h$ are zero because
$1-r_h^i$ is a unit there. Write $K(X)=B(X^h)$.

For $y=r_e^j$, $j\ne0$, the norm of $A$ on the fiber
is exactly $B(y)$. For instance adjoin a root $v$ of
$X^h-y$ over $R$; the roots $v r_h^i$ have unit differences,
so evaluating their product proves the monic-resultant
formula. The adjoining algebra is free and the scalar
identity descends. In the identity fiber $X^h=1$ use the
known $h$th roots directly and omit $X=1$. Thus
$$
 \operatorname{Res}(S_d,A)\bmod C(t)
  =\prod_{i=1}^{h-1} A(r_h^i)\ \prod_{j=1}^{e-1}B(r_e^j).
$$
Cyclic multiplication and binary orbit blocks require no
field inverses, even with composite $C(t)$. For a composite
$h$, one can take successive prime-order subgroup norms and
compress after each. If the current variable is $U=X^c$,
the full dilation acts on $U$ by $r_h^c$, with effective
order $h/c$. After compression, the next prime-order
generator is simply $r_h^{h/\ell}$ for $\ell\mid h/c$.
The iterated product is the same full relative norm, but
runs on successively smaller cyclic polynomials. When the full
residue is a unit, dividing the cumulative products for
proper divisors of $d$ yields each $W_d\bmod C(t)$.
One can instead retain just the lower product on $S_s$
and its complementary product on $S_n/S_s$. The checker
has independently implemented binomial-fiber and composite
Bluestein variants, as well as the cyclic global product.

## Exact rational row space, with no singleton restriction

Group the actual $W_d$ into any fixed positive products
$W_1,\ldots,W_j$ (individual conductors are allowed).
For a good $t$ with $\gcd(C(t),\prod W_i)=1$, form the
Jacobi row
$$
 J_i(t)=\left(\frac{W_i\bmod C(t)}{C(t)}\right).
$$
All entries concern **whole rational norms**. Since
$C(t)=1\bmod8$, quadratic reciprocity and the supplement
at 2 give the exact description
$$
 J_i(t)=\prod_{p\ \mathrm{odd}}
       \left(\frac{C(t)}p\right)^{v_p(W_i)}. \tag{1}
$$
Every prime is counted once with its full rational
valuation, including all residue degrees and all places
at every chosen conductor. Products of signs can
therefore cancel only where the *true rational valuations*
cancel. In particular a negative sign on the full product
forces an odd rational valuation. Neither a dyadic word
nor a count of stationary roots is being substituted.

Fix a finite excluded set $S$ containing every prime
$p\le n$. Impose additionally that $t$ is a multiple
of each prime of $S$. At any such odd prime
$C(t)\equiv\Phi_s(0)=1$, so it is absent from (1).
Write signs as binary bits and let $v_p$ be the vector
$(v_p(W_i)\bmod2)_i$. The span of these **screened** Jacobi
rows is exactly the span of the actual rational columns
$v_p$ for $p\notin S$.

The inclusion toward rational columns is (1).
For the other inclusion fix such a support prime $p$.
The polynomial $\Phi_s(-T)\bmod p$ is squarefree of degree
$d=\varphi(s)\le s-1$, hence is not a square. By
[Weil's quadratic character-sum bound](https://pmc.ncbi.nlm.nih.gov/articles/PMC1079093/),
the absolute character sum is at most $(d-1)\sqrt p$.
There are at least $p-d$ nonzero values and
$p-d>(d-1)\sqrt p$ when $p>s^2$. Thus one can choose
$t\bmod p$ with character $-1$ and a nonzero value.
At every other odd prime dividing one of the $W_i$
impose $t=0\bmod\ell$; also impose the excluded
congruences and $t=0\bmod8$. CRT gives positive $t$
with all these conditions and $\gcd(C(t),\prod W_i)=1$.
Then (1) gives **exactly the individual rational
incidence column** $v_p$ as a Jacobi row. Conversely one
can prescribe either sign at every such $p$ simultaneously.
This removes the private-spot and singleton hypotheses:
the standard of proof is the actual rational parity at
$p$, including any cancellation at that prime.

In particular for each specified odd square, if no
prime at or below $n$ gives odd full valuation, its
discriminant is nonsquare **if and only if** some
screened square-root-level Jacobi probe has full sign
$-1$. This is a characterization, not a guaranteed
small probe. The CRT existence argument *uses an
actual* odd rational valuation, and cannot be used
to assert the existence of one.

## Small-height screening by row combinations

It is unnecessary to put all excluded primes into
each $t$, which could enlarge $C(t)$ substantially.
For every good small-height probe, store alongside
its Jacobi row the screen bits
$(\chi_p(C(t)))_{p\in S}$ in binary sign notation.
Binary elimination on these screen columns produces
products of probes whose total screen word is zero.
For such a combination, multiplying the Jacobi rows
cancels every contribution from $S$ in (1), whatever
its valuation vector is. There is no need to compute
individual small-prime depths. Since the hard-screened
probes are included among all combinations, this
formulation has the same eventual complete row space.

For the cutoff $n$, only *possible* small support primes
need to appear in the screen. For $p\le n$ the reduction
of $A$ is a unit times $H_b(X)^{p^a}$,
$a=\lfloor\log_p n\rfloor$, $b=\lfloor n/p^a\rfloor$,
$H_b=\sum_{i=1}^b X^i/i$. A zero gcd degree of
$H_b$ and $S_n$ excludes $p$ from every actual factor
$W_d$, even if a repeated-root scenario were possible.
It is enough to compute the geometric sum $S_n$ modulo
the small $H_b$ by binary doubling. Primes dividing $s$
are already neutral because $s\mid t$; 2 is neutral by
the mod-8 condition. This is a finite *support* screen,
not a claim about its members' valuation parity.

## Exact actual controls

Soft-screened modular probes at strict-Q3 degrees
$21^2$, $57^2$ and $111^2$ give full conductor rank 8
above the degree. Thus for each degree **every nonempty
union of its eight actual conductor blocks** has an odd
rational prime valuation above the degree. In particular
the whole discriminant does. There must be at least
eight independent above-degree prime columns; we do
not claim eight odd valuations of the full discriminant,
nor that every conductor has a private prime.

Listed by increasing $d\mid n,\ d>1$, with bit $i$ equal
to sign $-1$ in conductor slot $i$ (starting at zero):

| square root | certified binary row basis |
|---:|---|
| 21 | 130, 109, 247, 119, 211, 240, 181, 8 |
| 57 | 234, 103, 118, 8, 178, 165, 135, 76 |
| 111 | 230, 94, 240, 246, 104, 123, 239, 73 |

The entire binary matrices, not just the full row, are
replayed. The earlier root-83 and root-113 controls also
give ordinary above-degree rational certificates from
small moduli without a singleton screen. The proof is not
a claim that a fixed trial multiplier always succeeds:
at $s=7$, $t=56$ the block signs are $(-,-)$ so the whole
probe is inconclusive; $t=112$ gives $(+,-)$. This is a
failure of that one character probe, not of the conjecture.

Verification also includes 18 independently constructed full
and lower integer resultants, 56 individual conductor norm
comparisons, and four independent original finite-field
resultants at prime divisors of $C(t)$ that do **not** split
at the full level $n$. The 8-row certificates use 11, 9 and
11 small-height probes whose moduli have at most 142, 452
and 972 bits respectively. Exact reciprocal pairing,
screened elimination, quotient coefficient cancellation,
binomial substitution, and the three rank-8 binary
matrices are checked in Lean. The CRT/Weil step and the
ring-level norm linkage are mathematical proofs, not
claimed as a formal Yamamura endpoint. CPython 3.12.16,
python-flint 0.9.0 and SymPy 1.14.0 replay: 40.50 seconds,
281556 KiB peak RSS. Lean/Mathlib 4.36: eight unit tests,
5910 build jobs, both kernel replays. Research imports:
11 direct, 4665 transitive.

## Prime rows and higher-dimensional certificates

The row construction separates into two parts: evaluation of actual norms
and the quadratic character used to read them. An auxiliary rational prime
$\ell\equiv1\pmod8$, coprime to the product, can replace the composite
denominator in the second part without any splitting condition:
$\left(\frac{W_i}{\ell}\right)=\prod_{p\text{ odd}}
\left(\frac{\ell}{p}\right)^{v_p(W_i)}$. This has the same screened
row space as the composite method. Indeed, prescribe $\ell\equiv1\pmod{8s}$
and prescribe a nonzero residue with any desired quadratic sign at each
remaining prime of the finite actual support and the screen (use positive
signs on the screen). CRT and Dirichlet give a prime in that class avoiding
the finite support. A desired sign can only conflict with the $8s$ condition
at primes already screened; the screen may include all odd primes dividing
$s$. In particular every above-degree odd rational parity column occurs.
The proof uses neither singleton separation in a splitting field nor the
Weil bound, but, like the composite converse, does not force that a column
is nonzero.

For prime probes below the degree, write $b=\lfloor n/\ell^a\rfloor$
where $\ell^a\le n<\ell^{a+1}$. The residue of $A$ is a nonzero scalar
times $H_b^{\ell^a}$ with $H_b=X+\cdots+X^b/b$. Neither the scalar (even
conductor degree) nor the odd exponent changes a Legendre sign. If
$R=S_d\bmod H_b$ is nonzero and $u=\operatorname{lc}(H_b)$, the cumulative
resultant is
$\operatorname{Res}(S_d,H_b)=u^{d-1-\deg R}\operatorname{Res}(H_b,R)$,
since $d-1$ is even. Binary doubling computes the small remainder, without
constructing $A$ and often without constructing $S_d$. Above the degree
one can instead use $F_n$ modulo $\ell$. A zero resultant disqualifies
the probe. Multiplying cumulative signs by previously obtained
proper-divisor signs isolates each conductor.

The independent exact prime replay certifies full above-degree rank at:

| odd root | degree | rank | distinct prime probes used | small-prime screen size |
|---:|---:|---:|---:|---:|
| 165 | 27225 | 26/26 | 37 | 14 |
| 231 | 53361 | 26/26 | 39 | 16 |
| 1785 | 3186225 | 80/80 | 128 | 48 |

All probes for the last row are at most 4049. Each nonempty subset of
conductor factors has a product with some odd valuation at a prime
**above its degree**. In particular this holds for the actual total
product. Rank 80 requires at least 80 independent rational prime
columns across the individual factors; it does *not* assert 80
odd-valuation primes in the total product, nor private prime columns.
At root 165 a separate composite-denominator computation also has
rank 26. The JSON certificates carry the exact probe combinations and
the prime replay independently recomputes their signs; the companion
Lean file checks the binary basis claims by kernel evaluation. Neither
method factors any full resultant.

## Replay and remaining gap

    python3 Yamamura/Research/check_square_root_jacobi.py
    python3 Yamamura/Research/check_square_root_prime_rows.py
    python3 Yamamura/Research/check_square_root_jacobi.py --wide-composite  # optional longer replay
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Mathematical boundary: this gives a complete *certificate
space*, not a proof that its full-product functional is
nonzero at every prescribed degree. The missing pointwise
step is to force a nontrivial rational parity column (or
a passing probe with no assumed existence), not merely
to separate cyclotomic labels over splitting fields.
