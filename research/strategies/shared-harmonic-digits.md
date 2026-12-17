# How often can primes through the degree cancel across a cofactor cut?

[Issue #871](https://github.com/porarrirr/yamamura-conjecture/issues/871) ·
[finite divisibility](../../Yamamura/Research/SharedHarmonicDigits.lean) ·
[logarithmic bound](../../Yamamura/Research/SharedHarmonicWeight.lean) ·
[controls](../../Yamamura/Research/check_shared_digits.py)

Write $m=bq$ with $3\le b<X$ odd and $X\le q<2X$ prime. Put $n=m^2$,
$L_n=\operatorname{lcm}(1,\ldots,n)$ and $R_d(n)=\operatorname{Res}(\Phi_d,L_nF_n)$.
Use the cut from [#980, §1](https://github.com/porarrirr/yamamura-conjecture/blob/b09c40e6a302397c0f37b53483b5ba50bac5db0f/research/strategies/mixed-cofactor-cut.md).
$$
 U=\prod_{1<t\mid b^2}R_t(n),\qquad
 V=\prod_{q\mid d\mid n}R_d(n),\qquad
 S_b(q)=\sum_{\substack{p\le n\ {\rm prime}\\p\mid U,\ p\mid V}}\log p .
$$
Count each prime once per $q$, even when either valuation is even.
All resultants use the original degree in their second argument.

## 1. Results and scope

For fixed $b$, outside at most $X^{1/3+o(1)}$ primes in the interval,
$S_b(q)<X/\log X$. More generally, for fixed $0\le\delta\le1/7$,
$$
 \#\{q:S_b(q)\ge X^{1-\delta}\}
       \le X^{1/3+14\delta/3+o(1)},\qquad
 \sum_q S_b(q)\le X^{13/7+o(1)}.                               \tag{1}
$$
There is no condition on $q-1$. The proof applies to **any** subset
of the interval, so the first estimate gives a saving even relative to
the length of an interval of size $X^{1/3+\epsilon}$ at $\delta=0$.
This makes no assertion about the number of primes in short intervals.

Section 4 also allows $b$ to grow. These bounds are paper results.
The sharper exceptional count uses the pointwise paper inequality
[of #986, §5](harmonic-orbit-jets.md). Section 5 gives the same total
bound and a weaker exceptional count without that inequality.
Section 2 is the finite Lean argument underlying both proofs.

Only the application in §6 uses additional band hypotheses. In particular,
the exceptional set could contain every residual root in the range.
A chosen root, primes above the degree and roots without a large prime
factor remain genuine obstacles to solving #871.

## 2. A single integer controls incidences from different degrees

For $1\le j<p$ write $H_j(Z)=\sum_{i=1}^j Z^i/i$ and put
$$
 C_{jt}=\operatorname{Res}(\Phi_t,L_j H_j/Z)\in\mathbb Z .
$$
Say that $d>1$ occurs at $(p,j)$ if $p\nmid d$ and there exist $N,e$
with $e\ge1$, $p^e\le N<p^{e+1}$, $j=\lfloor N/p^e\rfloor$ and
$p\mid R_d(N)$. Neither $N$ nor $e$ needs to be common to the occurrences.
This is the Lean predicate **Hit**.

For each such $d$ the [local factor theorem](harmonic-orbit-jets.md)
gives an irreducible factor of $H_j/Z$ over $\mathbb F_p$ of degree
$\operatorname{ord}_d(p)$ dividing $\Phi_d$. For different $a,d$
these factors are coprime since $Z^{ad}-1$ is squarefree modulo $p$.
Thus for every finite set of distinct occurrences at fixed $(p,j)$,
$$
                   \sum_d\operatorname{ord}_d(p)<j.                 \tag{2}
$$
Also $p\mid C_{jd}$, since multiplication by $L_j$ preserves the
factor. The resultants $C_{jt}$ for $t>1$ are nonzero. The unique
highest power of two up to $j$ produces a single monomial modulo two
after clearing, and $\Phi_t$ has constant coefficient one.

Consider any finite list $(p_i,j_i,d_i)$ of distinct triples as above,
with $j_i$ in a finite set $J$ of positive integers. Suppose that some
$t_i$ in a fixed finite set $T$ of indices $>1$ also occurs at
$(p_i,j_i)$ and $j_i\le A\operatorname{ord}_{d_i}(p_i)$ for an integer
$A\ge1$. Then
$$
 \prod_i p_i\ \bigg|\ \left(\prod_{j\in J}\prod_{t\in T} C_{jt}\right)^{A-1},
 \qquad
 \sum_i\log p_i\le (A-1)(\log4+5)
        \left(\sum_{t\in T}\varphi(t)\right)\left(\sum_{j\in J}j\right).
                                                                    \tag{3}
$$
Indeed (2) allows at most $A-1$ labels per $(p,j)$. Each prime at
digit $j$ divides the corresponding product over $T$. Multiply over
digits **after** taking account of multiplicities within each digit.
For the second inequality use $|C_{jt}|\le(jL_j)^{\varphi(t)}$ by
evaluation at complex primitive roots and
$\log L_j\le(\log4+4)j$ by Mathlib's Chebyshev estimate.
The formal statements are **sum_orders**, **Hit.dvd_short**,
**shortRes_ne_zero**, **few**, **product_dvd**, **short_log** and
**log_weight** in the namespace **Yamamura.Research.SharedHarmonicDigits**.

## 3. Summing the crossing primes

For any subset $\mathcal Q$ of the primes in the interval and integer
$A\ge1$ the bound is
$$
 \sum_{q\in\mathcal Q} S_b(q)
 \ll |\mathcal Q| X^{o(1)}\left(\frac{b^2X}{A}+(b^2X)^{2/3}\right)
       + b^{14/3} A^{11/3} X^{4/3}.                              \tag{4}
$$
All divisor and logarithmic losses are uniform for $3\le b<X$.
We use $\tau(k)=X^{o(1)}$ for $k\le4X^2$. Indeed for each fixed
$\epsilon>0$, $s+1\le 2^s\le r^{\epsilon s}$ for all large primes $r$,
and each of the finitely many other primes costs a bounded factor.

For a fixed $q$, remove $p\mid bq$ at cost at most $\log(bq)$.
Choose $p^e\le n<p^{e+1}$ and $j=\lfloor n/p^e\rfloor$. Then
$pj\le n$, $1\le j<p$ and $j<bq$ (split at $p=bq$).
Each remaining prime has occurrences $t\mid b^2$, $t>1$, and
$d=q^i a$ with $i\in\{1,2\}$, $a\mid b^2$. By (2),
$$
 f=\operatorname{ord}_q(p)\mid h=\operatorname{ord}_d(p),\qquad h<j .
$$

**Conductors containing $q^2$.** Use this case first whenever available.
As in [#986, §4](harmonic-orbit-jets.md), put $g=\operatorname{ord}_{q^2}(p)$.
Then $g\mid q(q-1)$, $g<j<bq$. For fixed $g$ the $M_g$ primes in
question lie in the subgroup of size $g$ modulo $q^2$ since the unit
group is cyclic. Counting integers up to $n/g$ gives $M_g\le b^2+g$.
All unordered products of two such primes, allowing repetition, are
distinct by unique factorization and stay in the subgroup. Counting
integers up to $(n/g)^2$ gives
$M_g^2\le 2(b^4q^2/g+g)$. Use the first bound up to $g=(b^2q)^{2/3}$
and the second above it. Both $b^2$ and $\sqrt{bq}$ are at most
$(b^2q)^{2/3}$. Summing over $g$ and charging $\log n$ gives the
second term inside the parentheses in (4).

**Large ratio $j/f$.** If $j>Af$ then $p<n/(Af)$ and $f<bq/A$.
For each $f\mid q-1$ there are at most $f$ allowed residue classes
modulo $q$. There are at most $b^2q/A+f$ integers in these classes up
to $n/(Af)$. This accounts for the first term in parentheses.

**Small ratio $j/f$.** Choose just one $d=qa$ and one $t$ per remaining
pair $(q,p)$. By [#986, (8)](harmonic-orbit-jets.md), the orbit of size
$h$ in the $d$-th roots of unity satisfies $h^4<2^{16}d^2j$. Therefore
$$
 j\le Af\le Ah\quad\Longrightarrow\quad
 j^3 < 2^{16} A^4(2b^2X)^2 .
$$
Apply (3) with $J$ the positive integers up to the cube root on the
right and $T$ the nontrivial divisors of $b^2$. The triples are distinct.
Indeed $q$ is the unique prime divisor of $d$ exceeding $b$, even when
$q\le b^2$. The factor $\sum_{t\in T}\varphi(t)=b^2-1$, and
$\sum_{j\in J}j\ll A^{8/3}(b^2X)^{4/3}$. This proves (4).
In particular the cost of these primes is independent of $|\mathcal Q|$.

## 4. Consequences

For fixed $b$ choose $A=\lceil X^{1/7}\rceil$ and all primes to get the
total in (1). To count exceptions, take just the primes with
$S_b(q)\ge X^{1-\delta}/\log X$, and use
$A=\lceil X^{\delta+\epsilon}\rceil$ for any fixed $\epsilon>0$.
The first part of (4) is eventually less than half the sum on the left.
Dividing the other part by the threshold and letting $\epsilon$ decrease
to zero proves (1), even with the logarithm in the threshold.

For growing cofactors use $Y\le m<2Y$, $b\le Y^\beta$,
$\beta,\delta\ge0$ and $8\beta+14\delta/3<2/3$. Then
$$
 \#\{(b,q): S_b(q)\ge Y^{1-\delta}/\log Y\}
       \le Y^{1/3+8\beta+14\delta/3+o(1)} .                       \tag{5}
$$
Indeed use $X=Y/b$ and $A=\lceil bY^{\delta+\epsilon}\rceil$.
The per-prime terms are bounded by
$Y^{o(1)}(Y^{1-\delta-\epsilon}+(bY)^{2/3})$, small enough to absorb
since $2(1+\beta)/3<1-\delta$. The last term of (4) is
$O(b^7Y^{4/3+11(\delta+\epsilon)/3})$. Sum over $b$ and divide as
before. In particular at $\delta=0$ this gives a power saving for
$\beta<1/12$.

## 5. An alternative proof of the total bound using gaps

Fix $b$. The large-ratio estimate in §3 applies to **both** layers.
For $j\le Af$ use (3) with $1\le j\le J$ and both layers, costing
$O_b(AJ^2)$. We give a different bound for $j>J$.

Fix $p$ and a nonzero $z$ in its algebraic closure. Among
$K\le j<2K$, $j<p$, at most $O(K^{2/3})$ digits satisfy $H_j(z)=0$.
For two such digits $j,j+s$, the polynomial
$$
        \sum_{i=1}^s z^i\prod_{\substack{1\le r\le s\\r\ne i}}(Z+r)
$$
vanishes at $Z=j$ by subtraction. Its value at $-1$ is
$z(s-1)!\ne0$ as $s<p$. Thus at most $s-1$ starting points are
possible per gap. For consecutive zeros, gaps up to $K^{1/3}$ give
$O(K^{2/3})$ starting points by summation and longer gaps give the same
bound by their total length.

There are at most $b^2-1$ nontrivial $b^2$-th roots to test. Each $(p,j)$
costs at most $A-1$ incidences by (2), since $q$ is again recovered from
the conductor. Since $p\le4b^2X^2/K$, the block costs at most
$O_b(A X^2 K^{-1/3}\log X)$. Sum geometrically above $J$ and choose
$J=\lceil X^{6/7}\rceil$. This gives, independently of (8) of #986,
$$
 \sum_{q\in\mathcal Q} S_b(q)
 \ll_b X^{o(1)}\bigl(|\mathcal Q|X/A+A X^{12/7}\bigr).
$$
Taking $A=\lceil X^{1/7}\rceil$ reproduces the total in (1). The
exceptional bound from this argument alone is $X^{5/7+2\delta+o(1)}$.

## 6. What a square discriminant would force

Fix $c>0$, $B=\lfloor cm\rfloor$ and suppose the two finite tests of
[#980, §3 of the companion note](https://github.com/porarrirr/yamamura-conjecture/blob/b09c40e6a302397c0f37b53483b5ba50bac5db0f/research/strategies/mixed-divisors.md)
hold for the degree in question. For each signed nonsquare $a$ of
absolute value at most $3^B$ and each $k=1,2$, assume there is an odd
prime $r$ with $kr^e\le n<(k+1)r^e$ for some $e\ge1$ and $a$ nonsquare
modulo $r$ (zero counts as square).

For fixed $b$, or in (5) at $\delta=0$, we have $b^2=o(m)$. Hence the
second-band atom $(2^{b^2}+1)/3$ has size at most $3^B$ eventually and
is nonsquare modulo 4. The second test makes $U$ nonsquare and the
first makes its squarefree part exceed $3^B$ by
[#980, §2](https://github.com/porarrirr/yamamura-conjecture/blob/b09c40e6a302397c0f37b53483b5ba50bac5db0f/research/strategies/mixed-cofactor-cut.md).
If the discriminant is square, $UV$ is square by the
[full-product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
Thus outside the exceptional sets above, a square would require
$$
       \sum_{\substack{p>n\\v_p(U),\,v_p(V)\ {\rm both\ odd}}}\log p
             \ \ge B\log 3-S_b(q)\ \ge (c\log 3-o(1))m .
$$
This leaves even the possibility of a single large prime. No source of
the band tests is asserted here and no GRH axiom is added.

## 7. Reproduction

Run `python3 Yamamura/Research/check_shared_digits.py` with Python 3.12.16 and SymPy 1.14.0.
For $1\le j\le20$, every odd $3\le d\le35$ and every prime
$j<p\le97$ coprime to $d$, the 6,781 divisibility comparisons agreed
with polynomial gcd over the residue field. There were 98 hits in
90 nonempty fibres. The script checks (2), then the multiplicity
and product in (3) with $T=\{3,5,7,9\}$ and large labels outside $T$.
The incidence counts were $0,1,2,4,4$ at $A=2,4,8,16,32$ respectively.

The repeated-prime control takes $p=439$, $j=144$, $t=3$,
$(d,N,e)=(73,12231254025,3),(219,5349316753881,4)$.
The roots $267,415,246$ of $H_j$ have orders $3,73,219$ respectively.
Both odd squares have the stated digit and are divisible by the required
orders. The congruence $L_NF_N\equiv (L_N/p^e)H_j(X)^{p^e}\pmod p$
then gives the actual occurrences. These controls do not test asymptotic
exponents or residual membership. The next arithmetic goal is a pointwise
bound for the remaining charges in §3 and for the common odd support
above $n$ in §6.
