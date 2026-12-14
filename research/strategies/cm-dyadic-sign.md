# Dyadic sign supplement to #910 (paper only)

This supplement uses the notation of the [paper
candidate](https://github.com/porarrirr/yamamura-conjecture/blob/6f51c96059492a842d6d71e899919211f32088b6/research/strategies/cm-fourth-depth.md).
It is not a proof of #870. No additional Lean declaration is asserted here.

Let $q\ge5$ be a prime with $q^2$ in strict Q3, $q-1=Nh=2mh$ with $N$ a power of two and $h>1$ odd.
Assume $W=RS$ is a square and some odd-weight mask has row order $s\ge m$, so
$Y=d\xi^2$ for the signed squarefree companion $d\equiv3\bmod4$.
Let $f,e$ be the respective orders of the images of $2,3$ in
$G=\operatorname{Gal}(E/\mathbf Q)$.
Then
$$
 e\le\max(f,2),\qquad
 f\ge4\quad\Longrightarrow\quad
 T_0\equiv\operatorname{sgn}(d)(-1)^{[e=f]}\pmod4,
 \qquad T_0=\sqrt{RS}.
$$
Compare [#889](https://github.com/porarrirr/yamamura-conjecture/pull/889)
for the obstruction from nontrivial action of 3 after passing to
the real quotient split at 2. The sign formula additionally ties the
positive rational root at 2 to its forced residue at the ramified prime.

## Proof of the sign formula

Use the half-orbit $J=\bigcup_{i<m}g^iH$ in the nonzero residues mod $q$,
where $|H|=h$. Put $P_J=\sum_{j\in J}\zeta_q^{jM/4}\bmod2$ and
let $F=\sigma_2$ act on $\mathcal O_E/2$. We have
$$
 Y\equiv -1+4v\bmod8,\qquad v=(F+\sigma_{-3})P_J .
$$
Here a lift of the displayed binary expression may be used after multiplying by 4.
To check this, in every factor with root $x$ put $y=x^{M/4}$. Removing
$(L/M)x^M$ leaves, modulo 8,
$$
 1+2a_y+4 b_y,\qquad a_y=y^{-2}-y^2,\qquad b_y=y^{-3}+y^{-1}+y.
$$
The removed roots multiply to 1 since each subgroup sum is zero, and
the removed scalar has even exponent. In the total product the lower
roots form an inverse transversal, and the upper roots occur in complete
fibres (with multiplicities according to the odd weight $w$).
Consequently
$$
 \sum a_y=-1-2\sum_{j\in J}\zeta_q^{2jM/4},\quad
 \sum b_y=\sum_{j\in J}\zeta_q^{-3jM/4}-1,\quad
 \sum a_y^2=-q-q(q-1)w .
$$
Thus $\sum_{i<j}a_i a_j=((\sum a_i)^2-\sum a_i^2)/2\equiv1\bmod2$.
Combining proves the formula for $v$.

As 2 is unramified and $Y/d\equiv1\bmod4$, write
$\xi=1+2U$ in the semilocal dyadic ring. Reducing $U$ mod 2 gives
$$
 U+FU=v+\delta,\qquad \delta=(d+1)/4\bmod2 .
$$
For $f\ge2$, $c=F^{f/2}$, so
$$
 U+cU=(1+F+\cdots+F^{f/2-1})(v+\delta).
$$
This must be a *rational scalar* since
$\xi\bar\xi=T/|d|$, $T=T_0 S^{(w-1)/2}$, and
$\xi\bar\xi\equiv1+2(U+cU)\bmod4$.
When $f=1$ instead, $v=\delta$ must be scalar.

Work in the regular $\mathbf F_2[t]/t^N$ module with $t=1+g$.
The exact order of $P_J$ is $m-1$ since $P_J=t^{m-1}P_0$ for the
normal-basis generator $P_0=\sum_{j\in H}\zeta_q^{jM/4}\bmod2$ (a conjugate of $P$ in #910). For $f\ge2$ the half trace operator
has order $(f/2-1)N/f=m-N/f$, and $F+\sigma_{-3}$ has order
$N/\operatorname{ord}(\sigma_{-3}/F)$, with zero counted as $N$.
Thus if $e>f$, the nonconstant expression on the right has order
strictly less than $N-1$, impossible. If $f=1$ then $e>2$ similarly
makes $v$ nonscalar. This proves $e\le\max(f,2)$.

For $f\ge4$, the half trace kills $\delta$. In the cyclic group
of order $f$, $c$ is a square. The element $\sigma_{-3}/F$ is a
generator precisely if $e<f$. Accordingly $U+cU$ is 1 if $e<f$
and 0 if $e=f$. A nonzero scalar in this binary module is necessarily
1, the full normal basis sum. It follows that
$T\equiv |d|(-1)^{[e<f]}\bmod4$. The product of the conjugates of $b$
is $S\equiv1\bmod4$ by the trace of its constant dyadic mark (also
[#868](https://github.com/porarrirr/yamamura-conjecture/pull/868)).
Since $|d|\equiv-\operatorname{sgn}(d)\bmod4$, this gives the claim.


## Boundary fourth-depth mismatches without the high-row assumption

For any $s\ge m$ define
$$
 M_+=\operatorname{sf}(|d|T_0),\qquad
 M_-=\operatorname{sf}(|d|T_1),\qquad T_1=T_0S .
$$
These agree with the two fourth-depth supports of #910 when $s>m$.
Both are supported only on primes **split in $E$**, including when
$s=m$. To see this, the mask lift $B+2$ keeps the binary rows and
$d$ unchanged: $Y$ changes by a square. Its $T$ is multiplied by
$S$, so the two lifts realize the two displayed squareclasses.

At any unramified rational prime $p$ index the integer depths by
$a_i=v_{g^{-i}\mathfrak p}(z)$ on the repeated list of $N$ places, so
$v_{\mathfrak p}(Y)=\sum_{i<m}a_i$. Reversing the indexing preserves row order since
$1+g^{-1}=g^{-1}(1+g)$. As $s\ge m$, opposite
depths have the same parity. Then
$$
 v_p(|d|T) \equiv
 \frac12\sum_{i<m}(a_{i+m}-a_i)\pmod2.
$$
Indeed $v_p(T)=\frac12\sum_{i<N}a_i$, while $v_p(|d|)$ has the
parity of $v_{\mathfrak p}(Y)$. If $p$ is not split the decomposition
group contains complex conjugation, so the differences are all zero.
The primes $2,q$ are units. Each prime in a displayed squarefree
kernel therefore requires an odd number of opposite pairs with
difference $2\bmod4$ in the corresponding lifted mask.

For $f\ge4$, the sign formula and $S\equiv1\bmod4$ imply
$$
 M_+\equiv M_-\equiv (-1)^{[e<f]}\pmod4.
$$
Here odd squares are $1\bmod4$. In particular if $e<f$, **each**
support contains a split prime $3\bmod4$ under the square and row
hypotheses, without GRH, even at the boundary $s=m$. The two supports may share primes. Any designated
prime of odd valuation in both layers enters precisely one support
since the two products differ by the factor $S$. Thus at least one
such mismatch prime avoids that designated common prime. No
difference modulo four alone implies an odd rational valuation in $W$.

## A restricted exceptional branch under Dirichlet GRH

For $q\ge10^6$ and $s>m$ the GRH bound of #910 gives
$$
 h<2^{1/4}(10\log q+14)<12\log q+17 .
$$
Put $k=\log_2 N$. Thus $N>(q-1)/(12\log q+17)>4096$ (the latter
ratio increases for $q\ge10^6$), so $k\ge13$. Since $q\equiv1\bmod8$,
2 is a quadratic residue, and hence $f\le N/2$. The bound on $e$ forces
3 also to be a quadratic residue; reciprocity yields $q\equiv1\bmod3$,
i.e. $3\mid h$.

In fact $f\ge16$ throughout this exceptional branch. If $f\le8$ then
$2^{8h}=1\bmod q$. Write $8h=ak+r$, $0\le r<k$. As
$h2^k=-1\bmod q$, this implies
$$
 2^r=(-h)^a\bmod q.
$$
The bounds above imply $h<20k$ for $k\ge13$ and $h<10k$ for $k\ge1280$:
indeed $\log q<0.7 k+\log(2h)$, so $h-12\log(2h)<8.4k+17$.
The left side increases for $h>12$ and already exceeds the right
side at the corresponding thresholds (derivatives in $k$ preserve the inequalities).
For $k\ge1280$ therefore $a<80$ and
$h^a<(10k)^{80}<2^k$; check the last inequality at $1280$
using $12800<2^{14}$, then take logarithmic derivatives.
Both sides of the congruence have difference of magnitude
less than $2^{k+1}<q$ and cannot be equal since $h>1$ is odd
and $8h>0$.

For $13\le k<1280$, the companion Python check uses only integers.
Using $\log q < 0.7\operatorname{bitlength}(q)$ gives the safe filter
$h\le\lfloor 42\operatorname{bitlength}(q)/5\rfloor+17$; discard
$a\operatorname{bitlength}(h)<k$ by the same size argument.
All 37,537 remaining pairs fail the congruence, without assuming primality.
In particular $T_0\equiv(-1)^{[e<f]}\bmod4$ in this branch.
These conditions do not establish a new excluded residual root.

## Checks

Python 3.12.16, standard library. Run
`python3 Yamamura/Research/check_cm_dyadic_sign.py` from the project root.
The [checker](../../Yamamura/Research/check_cm_dyadic_sign.py) uses every eligible
$q\le5000$ (133 cases), and directly multiplies the actual normalized
harmonic factors modulo 8 in the cyclic group rings at every eligible
$q\le83$ (six cases). The upper transversal product is scalar mod 8
in those checks, so every rotated product of odd weight has that value.
Additionally, all depth vectors modulo 4 of lengths 2, 4, 8 with matching
parity at opposite indices are checked at every admissible repetition
(4,468 configurations). The finite checks are not a proof of the
general number-field input or the GRH estimate.
