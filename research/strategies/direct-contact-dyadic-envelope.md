# The strict-Q3 direct contact word splits dyadically, with exact 2-parts

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7653128230).
This lifts the direct scalar contact word of [#800](https://github.com/porarrirr/yamamura-conjecture/pull/800),
not the inverse-moment minors of [#775](https://github.com/porarrirr/yamamura-conjecture/pull/775).
It removes the ambiguity of the dyadic squareclasses in the corank-two
formula, leaving genuine odd reciprocity conditions.

Use the notation of #800:
$$
\begin{gathered}
 J=J(1),\ H=J(X),\ R=Q(1),\ X_2=Q(X),\ K=Q(1-X),\quad
 s_2=R+X_2-K,\\
 \Delta=s_2^2-4RX_2,\qquad
 \mathcal N=(RH^2-s_2HJ+X_2J^2)/W.
\end{gathered}
$$
Here $n$ is an actual odd square in the strict third dyadic quartile.
For every such $n$:

* $v_2(\Delta)=4$. The odd unit $\Delta/16$ modulo 16 is
  7 at $n=25$, 13 at $n=49$, and **1** for every $n\ge441$.
  In particular the auxiliary contact discriminant is a square
  in $\mathbb Q_2$ except for the two indicated degrees.
* $v_2(K)=v_2(\mathcal N)$, with values 3 at $25$, 4 at $49$,
  and **5** for every $n\ge441$. The two odd units agree modulo 8.
  Their common residue is 5 at $25$ and $49$, 7 at $441$,
  and $(n-13)/4\bmod8$ for every $n\ge841$.
* For $n\ge441$ one has the virtual word identities modulo 256:
$$
 WX_2\equiv H^2,\quad
 \mathcal N\equiv X_2K,\quad
 W\Delta\equiv X_2(J-H)^2-4WX_2K .
$$
In particular $\mathcal N/K$ is a square in $\mathbb Q_2$ in
all cases, including the two small exceptions.

## Why the normalized inverse gives a virtual factorization

Let $M_2=2^{\lfloor\log_2 n\rfloor}$, $B=M_2F_n$.
First work with the normalized weights $B$, whose norm is a
unit $W_B\equiv1\bmod8$. This latter assertion follows by
multiplying reciprocal pairs of the sparse Q3 mod-8 expansion:
the two total nonidentity root sums of powers 3 and 4 are both
$-1$, so their combined correction modulo 8 vanishes.
The actual odd scale $\lambda=L_n/M_2$ multiplies a jet of order
$j$ by $\lambda^{n-1-j}$. These factors preserve all displayed
2-valuations and the relevant odd units modulo 8, and preserve
the residue of $\Delta/16$ modulo 16 because its scale exponent
is a multiple of four.

For precision 512 and sufficiently large $n$, set
$Y=X^{M_2/256}$. The normalized polynomial in this coordinate
has coefficients $256/j$ interpreted 2-adically at indices
$1\le j\le b=\lfloor 256n/M_2\rfloor$, with
$384\le b\le447$. Its only odd monomial is $Y^{256}$.
The constant vanishes at this precision. Write
$B=Y^{256}(1+U)$ with $U$ even, and invert by the finite
geometric series through $U^8$. The complete finite Laurent
calculation over the **64 coefficient bands** gives:
$$
 \begin{split}
 c=[Y^0]B^{-1}&\equiv68\pmod{128},\\
 d=[Y^0]B^{-2}&\equiv208\pmod{512},\\
 b_0=B^{-1}(1)&\equiv5\pmod8 .
 \end{split}
$$
Both inverse supports lie between $-1536$ and $768$.

Here is the no-wrap proof, needed for these Laurent constants
to be the actual cyclic constants. For an odd root $s$ with
$n=s^2$, $s\ge1793$, and $j\in\{0,1,2\}$ suppose
$rM_2/256+j=\ell n$ is a possible cyclic-zero exponent of
a shifted inverse or shifted inverse square. The support bounds
and the strict Q3 inequalities imply $|\ell|\le3$.
Reduction modulo 8 forces $\ell=j$ since $M_2/256$ is
divisible by 8 and $n\equiv1\bmod8$. If $j=0$, then $r=0$;
otherwise $0<r=256j(n-1)/M_2<896$. The odd part of
$n-1=4((s-1)/2)((s+1)/2)$ is at least $(s-1)/2\ge896$,
a contradiction because the odd part of $r$ contains it.
The genuinely wrapped small-root range is instead checked
directly by the exact cyclic trace computation, with a separate
dense implementation at $25,49,441,841$.

In the no-wrap range, put $P=nc$, $Q=nd$ and $b_0=B^{-1}(1)$.
The traces of $B^{-1},XB^{-1}$ are $P-b_0,-b_0$.
The three inverse-square traces with shifts $0,1,2$ are
$Q-b_0^2,-b_0^2,-b_0^2$. Newton's second coefficient then gives,
after dividing jet values by $W_B$,
$$
 \begin{split}
 J/W_B&=P-b_0,\qquad H/W_B=-b_0,\qquad X_2/W_B=b_0^2,\\
 K/W_B&=(P^2-Q)/2,\qquad
 R/W_B=b_0^2-Pb_0+K/W_B.
 \end{split}
$$
These are congruences modulo 256 (the traces used to divide
by 2 were kept modulo 512). Straight algebra yields the three
virtual word identities, with $\mathcal N$ scaled by $W_B^2$
in the normalized word. Restore the odd common scale using
homogeneity.

Now $c^2\equiv16\bmod512$. Hence
$$
 \frac{K}{32}\equiv\frac{n(n-13)}4\,W_B
                \equiv\frac{n-13}4\pmod8.
$$
This residue is odd. Also
$\Delta/W_B^2=b_0^2(2Q-P^2)\equiv16\bmod256$:
after dividing by 16 the residue is
$b_0^2(26n-n^2)\equiv9\cdot9=1\bmod16$.
The virtual identity $\mathcal N=X_2K$ then gives the same
odd unit modulo 8 after division by 32. The finite check gives
the stated three small exceptions and checks the identities
in the entire wrapped range where they are claimed.

## Exact reciprocity factors and their limitation

Let $m$ be the odd tame corank-two carrier of #800, and
assume the determinant is locally square on that sector.
For $n\ge441$ put $D=\Delta/16$ and $k_0=K/32$.
Then the first sign is $\left(\frac{-RD}{m}\right)$,
and the ratio of the two signs is
$$
 \left(\frac2m\right)\left(\frac{Rk_0}m\right)
 =\left(\frac2m\right)\chi_4(m)^{[n\equiv9\bmod16]}
     \left(\frac{m}{|Rk_0|}\right).
$$
Here $\chi_4(m)=(-1)^{(m-1)/2}$. This uses $R\equiv5\bmod8$,
$D\equiv1\bmod16$ and the stated $k_0$ class modulo 4,
including $n=441$. Similarly the first sign is
$\chi_4(m)\left(\frac{m}{|RD|}\right)$.
Terms with $m=1$ are simply +1. The remaining odd denominators
are actual arithmetic obligations. In particular removing
the dyadic ambiguity does not make the two odd Jacobi symbols
dependent in the required direction.

The word also has the exact identity
$4RK=(2R-s_2)^2-\Delta$, so $RK$ is a norm from the
auxiliary quadratic algebra. Under a square $W$ the completed
square of #800 likewise makes $R\mathcal N$ a norm.
This alone gives no odd Jacobi conclusion: at an unramified
inert odd prime the norm on residue units is surjective. It
does not force the contact-unit character to be positive at
such a prime. One must use further odd-place information, not
just the norm identities and the dyadic splitting.

## Verification

    python3 Yamamura/Research/check_direct_contact_dyadic_envelope.py
    python3 scripts/verify.py

Python checks all 64 Laurent coefficient bands, the analytic
wrap cutoff against every small actual square (180 strict-Q3
roots), and four independent dense cyclic replays.
Lean checks the exact virtual-word algebra and restoration of
the scalar norm; the Laurent-support and local-squareclass
arguments are written. No assertion that the two signs cannot
simultaneously match for arbitrary $n$.
