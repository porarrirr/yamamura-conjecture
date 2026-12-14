# A short-window bound for inert zeros and an actual third-band seed

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871),
[#136](https://github.com/porarrirr/yamamura-conjecture/pull/136),
[#215](https://github.com/porarrirr/yamamura-conjecture/pull/215),
[#230](https://github.com/porarrirr/yamamura-conjecture/pull/230),
[#246](https://github.com/porarrirr/yamamura-conjecture/pull/246),
[#448](https://github.com/porarrirr/yamamura-conjecture/pull/448) and
[#901](https://github.com/porarrirr/yamamura-conjecture/pull/901).

This is a pointwise **sufficient** test. It works at an arbitrary prescribed
odd square when its explicit input is available. It does **not** prove
that the test succeeds at every residual root. There is no GRH, abc,
conductor bound or assumption about random signs in this note. No graph
change or modification of the fixed target is proposed.

## The actual harmonic polynomial (Lean)

Use $n=m^2$ odd, $Q=2X^2+3X+6$, $G_n=1+\cdots+X^{n-1}$, and
$R_n=\operatorname{Res}(G_n,Q)$ as in
[the paired-orientation note](band3-opposite-radical.md).
This is the **auxiliary third-band resultant**, not an individual
conductor norm of the full polynomial. For $p\ge5$ prime,
$3p^e\le n<4p^e$ and $e\ge1$,
$L=\operatorname{lcm}(1,\ldots,n)$ has exact $p$-depth $e$. Only the
indices $p^e,2p^e,3p^e$ survive in $LF_n\bmod p$. Thus
$$
 LF_n \equiv c(XQ)^{p^e},\qquad c=(L/p^e)/6\ne0\bmod p,\qquad
 \operatorname{Res}(G_n,LF_n)\equiv c^{n-1}R_n\bmod p.
$$
The last step uses Frobenius, the even degree of $G_n$ and $G_n(0)=1$.
If $R_n$ is a nonresidue, the integral resultant cannot be square. The
existing integral-discriminant bridge, which removes the rational
square scalar before reduction, applies even when $p\mid n$.

In `Yamamura/Research/Band3Inert.lean`,
`third_resultant_mod`, `ThirdDetects.nonsquare` and `ThirdDetects.symmetric`
prove this through the actual discriminant and full symmetric group
($m\ge3$ for the latter). The integral test also permits $p=11$.
`third_of_lucas` gives the simpler sufficient test
$$
 11(6^n+2^n-u_n)\text{ is a nonresidue mod }p,\qquad
 u_0=2,\quad u_1=-3,\quad u_{j+2}=-3u_{j+1}-12u_j.
$$
That particular test is silent at 11. A zero in the third-band
resultant is never treated here as a nonresidue.

## The two orders and the cubic bound (Lean)

For the following estimates let $n$ be any positive odd integer,
$p>13$ a prime inert for the discriminant $-39$, and $A=2\alpha$,
$B=2\beta$ the conjugate roots of $X^2+3X+12$ over the residue field.
Thus $A^p=B,B^p=A$. The identity
$$
  11\,2^n R_n=(A^n-2^n)(B^n-2^n)
$$
implies that at a zero $p\mid R_n$ **both** factors vanish by
Frobenius. Put
$$
 a=\operatorname{ord}_p(3),\qquad b=\operatorname{ord}(A/B).
$$
Then $a,b\mid n$, $a\mid p-1$, $b\mid p+1$.
Since $n$ is odd, $\gcd(a,b)=1$ and $ab\mid n$.
In particular $a=1$ is impossible ($p\mid 2$), as is $b=1$
($A=B$). The excluded primes are harmless for the count: 2 is a
denominator prime, 3 and 13 ramify, 11 splits and is unsuitable for
division by 11. At 5 and 7 one can simply add at most two exceptions
if counting all smaller primes without the $p>13$ convention.

Two simultaneous **integer** divisibilities now apply:
$$
 p\mid 3^a-1,\qquad
 p\mid V_b,\qquad V_0=0,\quad V_1=1,\quad V_{j+2}=-3V_{j+1}-12V_j .
$$
Indeed $V_b(A-B)=A^b-B^b$. For $b\ge1$, $V_b$ is odd by the
recurrence, hence nonzero. Also $|V_b|\le6^b$ by induction since
$3\cdot6+12\le6^2$. There is no denominator or zero-height exception.

Fix a closed integer interval $[L,L+H]$, and count only primes
$p\ge6^k$ for a positive integer $k$. In a fixed $(a,b)$ fibre of $N$
such primes their product divides both nonzero integers, so
$kN\le a$ and $kN\le b$. Their pairwise differences are multiples of
$2ab$ because they are odd and obey the opposite congruences. For
$N\ge1$ this proves
$$
 2k^2(N-1)^3\le 2ab(N-1)\le H .
$$
For $N=0$ use truncated subtraction. Consequently, whenever $H<2k^2t^3$,
the total number of these **inert** zeros is at most $\tau(n)^2t$.
At exponent one this gives $O(\tau(n)^2(1+(n/\log^2 n)^{1/3}))$
by taking $k=\lfloor\log_6(n/4)\rfloor$ for large $n$.
There is no claim of this bound for split zeros. The all-prime
$O(n^{1/2+o(1)})$ bound in a fixed band was already known (#136/#246).

`third_inert_zero`, `third_order_fibre`, `third_inert_count`
prove the exact finite assertions. The definition `ThirdInert`
requires two distinct conjugate roots in some field of characteristic
$p$. The second module constructs these explicitly from
$(-39)^{\lfloor p/2\rfloor}=-1\bmod p$, by adjoining a square root
of $-39$ and using Frobenius.

## Localizing a negative sign (Lean)

Use the norm candidate from #215:
$$
 3^n=1\bmod p,\quad u=3^{(n+1)/2}\bmod p,\qquad
 T_n=11(4u+3)\text{ a nonresidue mod }p.
$$
Here $u^2=3,u^n=1$, so $u$ is a square. The formal proof
`third_norm_formula` uses the recurrence of the trace
$C_j=u_j/(2u)^j$ with parameter $z=-3/(2u)$ and the chord
$S_0=1,S_1=z+1,S_{j+2}=zS_{j+1}-S_j$. The invariant
$S_{j+1}^2+S_j^2-zS_jS_{j+1}=z+2$ gives
$C_{2j+1}=2-(2-z)S_j^2$. Hence at $n=2j+1$,
$$
  11uR_n=(4u+3)(2^j S_j)^2 .
$$
Thus the candidate forces a genuine nonresidue of $R_n$ unless $p$
is a zero. Two sufficient pointwise rules for the actual exponent-one
band $3p\le n<4p$ are formalized:

* `third_norm_window`: if a set of inert candidates in the band and
  in $[L,L+H]$ satisfying $p\ge6^k$ has size $>\tau(n)^2t$, where
  $H<2k^2t^3$, at least one member gives `ThirdDetects`.
* `third_norm_gcd`: a single inert candidate suffices when
  $6^{\gcd(n,p+1)}<p$. Otherwise a zero would imply
  $p\le |V_b|\le 6^b\le6^{\gcd(n,p+1)}$.

Both rules concern real third-band coefficients, not formal parity
rows. Neither supplies the needed candidates in every case. In
particular, small $H$ alone is not a prime-existence result.

## Sparse extraction for a prescribed order (paper argument)

For odd $d>1$ dividing $n$, require $n/3<(2d+1)^2$. Use the
**integer** progression $v_r=1+2dr$ with $r\ge1$, $v_r>13$,
$3v_r\le n<4v_r$, and retain only the inert residue classes
$(-39/v_r)=-1$. Split it into groups of equal $v_2(r)$. For each
nonempty group $B$ put
$$
 D_B=\gcd\left(\Phi_d(3),\prod_{r\in B}v_r\right),\qquad
 \lambda_B=\operatorname{lcm}_{r\in B}r .
$$
Then $D_B$ is exactly the squarefree product of the prime entries
$p=v_r$ in this group with $\operatorname{ord}_p(3)=d$.

Indeed if $\ell$ divides both $\Phi_d(3)$ and a term $v_r$, then
$\gcd(v_r,d)=1$ excludes every exceptional factor $\ell\mid d$.
Also $\ell\ne2,3$. Since $X^d-1$ is separable mod $\ell$, the order
of 3 is exactly $d$ and $\ell\equiv1\bmod 2d$. Crucially the cofactor
$v_r/\ell$ is also $1\bmod 2d$ just from $v_r\equiv\ell\equiv1$,
regardless of the orders at its other factors. A cofactor bigger than
1 would force $v_r\ge(2d+1)^2$, impossible. Thus this term is the
prime itself, appearing once; conversely every prime of the stated
order divides $\Phi_d(3)$ and occurs in the product. This is the
direct sparse-order step, not a use of Möbius inversion to extract all
prime progressions.

Apply the dyadic Euler/gcd idea of #448 **on these smaller groups**.
With $T_d=11(4\cdot 3^{(d+1)/2}+3)$, set
$$
 E_B=\gcd(D_B,T_d^{d\lambda_B}+1),\qquad
 W_B=E_B/\gcd(E_B,R_n).
$$
As $n/d$ is odd, $T_d=T_n\bmod p$ on this support. The exponent
$d\lambda_B$ is $(p-1)/2$ times the odd integer $\lambda_B/r$.
Euler's criterion therefore keeps every negative candidate, not just
the parity of their number. Removing the zeros gives exactly the
product of actual third-band nonresidues on the specified support.
One need only compute $R_n$ modulo $E_B$ by the quadratic recurrence.
There are $O(1+n/d)$ progression entries per $d$.
No lower bound $W_B>1$ is asserted. The extraction is an exact test
for a subset of probes, not an equivalent test for nonsquareness.

## Prime roots and replay

`Yamamura/Research/Band3InertCertificate.lean` proves
`third_prime_square_powers`. For an odd prime root $q$, it is enough
to find an odd **integer** $p>13$ in the band for $n=q^2$ satisfying
$$
 3^q=1,\qquad
 (-39)^{\lfloor p/2\rfloor}=-1,\qquad
 [11(4\cdot3^{(q+1)/2}+3)]^{\lfloor p/2\rfloor}=-1
 \pmod p .
$$
Indeed every prime divisor of $p$ is odd and gives 3 exact order
$q$, so its least prime divisor exceeds $q$. Since $p\le q^2$ this
proves primality. Then $q\mid p-1$ gives $\gcd(q^2,p+1)=1$,
so the individual rule applies.

The numerical certificate `third_58118941_check` proves strict Q3
at $q=58\,118\,941$, $n=3\,377\,811\,302\,961\,481$, a negative
third-band seed at $p=856\,049\,341\,627\,307=1+2q\cdot7\,364\,633$
(via `third_58118941`), discriminant nonsquareness and the full
symmetric group. Independent quadratic-algebra arithmetic gives
$R_n\bmod p=310\,287\,205\,478\,742$.
This is **not residual**: the same Lean check proves the Band-2
criterion at $149$ with exponent 7, whose tested value is
$52\bmod149$.

Run with Python 3.12.16 (standard library), Lean 4.36.0 and pinned Mathlib:

```sh
python3 Yamamura/Research/check_band3_inert.py
lake build Yamamura.Research.Band3InertCertificate
lake env lean -DwarningAsError=true Yamamura/Research/Band3Inert.lean
lake env lean -DwarningAsError=true Yamamura/Research/Band3InertCertificate.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The Python replay compares sparse gcd extraction to exhaustive trial
division for the 13 listed $(m,d)$ pairs, including empty controls
$q=449,463$ and several composite orders. The large example is checked
independently by trial division and binary arithmetic; it is one
witness, not an exhaustive search of large roots. At $m=524385$,
$p=541$, $e=4$ the norm sign is negative but $R_n=0\bmod p$,
demonstrating why dropping the zero check in general would be invalid.
This last control is **not** an exponent-one counterexample.

The outstanding task is still a negative sign for each residual root.
Even at strict-Q3 prime roots the norm-order subset can be empty as in
#901, so a complete proof must handle other probes or use another
route. The all-order sparse extraction and the Python replay are not
claimed as general formal proofs; the asserted Lean statements are
the ones named above.
