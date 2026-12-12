# The actual Band-2 zero is a p-adic lift, not an unusable sign

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7652937620).
This works on the zero cases explicitly left by the
Band-2 residual condition of #796. The new formula
retrieves a witness without any angular test.
It does not prove a pointwise selector of primes for
every strict-Q3 degree. Earlier related work includes
#203 (leading Band-2 resultant), #705 (general wild
threshold and deeper cases), and #797 (actual
angular-silent odd support).

Let \(n=s^2\) be an odd square and \(p\ge5\) an odd prime
with \(2p^a\le n<3p^a\), \(a\ge1\).
Write \(n=p^v m\), and \(P=p^a\).
Here \(a=\lfloor\log_p n\rfloor\), \(v\) is even, and \(m\)
is an odd square prime to \(p\).
Use \(\Phi=p^a F_n\) for the p-integral harmonic weight.
Modulo \(p\) it is the Frobenius twist of
\(H_2(X)=X+X^2/2\), so the only possible nonzero
contact is the residue \(-2\). It is stationary
precisely when \(2^n+1\equiv0\pmod p\), the
zero case of the usual Band-2 Jacobi test.
Let \(r\) be the Teichmüller lift of \(-2\), of odd
order dividing \(m\). The factor \(X-1\) does not
meet the contact, since \(H_2(1)=3/2\) is a unit.

## 1. One fresh digit decides many zero cases

Put \(c=\lfloor n/p^{a-1}\rfloor-2p\), \(0\le c<p\),
and \(H_c(X)=\sum_{j=1}^cX^j/j\). The exact
first divided digit is
\[
 \boxed{\displaystyle
 \frac{\Phi(r)}p\equiv
 \frac{3^p-3}{p}+4H_c(-2)+[a=1]\pmod p.}
\]
In particular one does not need to lift an
entire resultant or compute a degree-sized sum.

Here is the cancellation giving this formula.
Write \(r\equiv-2+pt\pmod{p^2}\); this is
\((-2)^p\) modulo \(p^2\), the Teichmüller
approximation. The top two terms give
\(r+r^2/2\equiv-pt\pmod{p^2}\).
The next coefficient layer, after division by
\(p\), consists of \(k\le 2p+c\), \(p\nmid k\),
with weights \(r^k/k\). Split them into two
complete blocks and one incomplete block.
As \(r^p=r\), it is
\((1+r)H_{p-1}(r)+r^2H_c(r)\).
The finite logarithm has the exact residue
\[
 H_{p-1}(-2)\equiv
 \frac{1-(-2)^p-3^p}{p}\pmod p.
\]
This follows from the binomial coefficients
\((\binom pj/p)j\equiv(-1)^{j-1}\pmod p\).
The \(-2\) Fermat term therefore cancels,
leaving the \(3\) Fermat term and the fresh
short row. The original constant contributes
\([a=1]\) and cannot be dropped.

A nonzero right side proves a full odd rational
discriminant valuation at \(p\), including when
\(p\mid s\); it is not necessary that any ordinary
angular marker at \(-2\) be negative.

## 2. Exact rational valuation and unit, including wild copies

Write \(d=v_p(\Phi(r))\) and
\(u=\Phi(r)/p^d\bmod p\). If \(v=0\), allow any
finite \(d\). If \(v>0\), the elementary phase
argument below gives the same exact conclusion
as long as
\[
                         d\le a-v+2 .
\]
Every critical root reducing to \(-2\) has
then exactly depth \(d\), with the same
normalized unit residue \(u\).

To see the wild statement directly, let
\(\eta\) have order \(p^k\), \(1\le k\le v\);
compare \(\Phi(r\eta)\) and \(\Phi(r)\).
Terms indexed by multiples of \(p^k\) agree.
At the level \(j=p^\ell h\),
\(0\le\ell<k\), \(p\nmid h\), group \(h\)
by its residue modulo \(p^{k-\ell}\). In a
phase write \(h=r_0+p^{k-\ell}b\), with
\(0\le b<p^{v-k}m\). Group \(b\) once more
modulo \(p^{v-k}\). On each of these final
classes, the inverses of the denominators agree
modulo \(p^{v-\ell}\); the Teichmüller powers
sum to zero because they run through \(m\)
consecutive powers of a nonidentity \(m\)-th
root (raising by a power of \(p\) fixes it).
Thus each phase coefficient sum is divisible by
\(p^{v-\ell}\). The original normalization gives
a factor \(p^{a-\ell}\), and the nontrivial
\(\eta^j-1\) has strictly positive valuation.
The difference therefore has valuation strictly
greater than \(a+v-2k+2\). Its minimum over the
wild layers is \(a-v+2\), as claimed.
This is a short phase proof of the shallow
nonidentity threshold compatible with #705; it
does not replace that work at the deeper layers.

There are exactly \(p^v\) roots above \(-2\).
All other critical residues are units.
Normalize the discriminant by its rational
\(p\)-power. Its valuation and leading residue
are exactly
\[
 \begin{split}
 v_p(\operatorname{Disc} F_n)&=
      v-a(n-1)+p^v d,\\
 \operatorname{ac}_p(\operatorname{Disc} F_n)&=
      \frac{m^2u}{3\cdot2^m}\pmod p .
 \end{split}
\]
For the second equality, the product of \(H_2\)
over the nonidentity \(m\)-th roots other than
\(-2\) is \(m/(3\cdot2^m)\). Indeed the product
of those roots is \((-2)^{-1}\), and the second
factor is the derivative at \(-2\) of
\((X^m-1)/(X-1)\), with the sign from its
odd number of factors. Raise the product to
\(p^v\), which is a Frobenius power in the
prime field. The \(p^v-1\) roots reducing to
1 contribute \((3/2)^{p^v-1}=1\).
The factor from the leading coefficient of
\(F_n\) is \(n\), with unit \(m\); its sign
is positive for an odd square degree.

The parity is \(d\bmod2\) and the leading-unit
character is \((6u/p)\), since \(m\) is a square
and odd. Thus:
- Odd depth proves rational nonsquareness.
- Even depth and \((6u/p)=-1\) also prove it.
- Even depth and \((6u/p)=+1\) give a genuinely
  locally square discriminant at that prime.

Since a zero would require the odd order of
\(-2\) to divide \(m\), it is impossible for
\(a=v\) (which would give \(m=2\)).
So even the first two integer depths lie within
the simple wild uniform cutoff.

### Exact deep wild classification in the same Band-2 zero tests

For completeness the general #705 layer formula
specializes to a particularly short rule here:
no angular unit sign is needed. Define
\[
 W_k=a+v-2k+2,qquad e_k=p^{k-1}(p-1),qquad
 R=\begin{cases}
 1,&H_{p-1}(-2)\ne0,\
 3,&H_{p-1}(-2)=0.
 \end{cases}
\]
The norm contribution from the \(k\)-th wild layer
over \(-2\) has valuation
\(e_kd\) if \(d\le W_k\), and
\(e_kW_k+p^{k-1}R\) otherwise. Its normalized
unit is 1 modulo \(p\) in either case.
Thus at **all depths** the exact valuation and
unit are
\[
 v-a(n-1)+d+
 \sum_{k=1}^v
 \begin{cases}
       e_kd,&d\le W_k,\
       e_kW_k+p^{k-1}R,&d>W_k ,
 \end{cases}
 \qquad \frac{m^2u}{3\cdot 2^m}\pmod p.
\]
In particular the valuation parity is
\(d+\#\{k:d>W_k\}\bmod2\), since both possible
values of \(R\) are odd.

Here is a direct specialized proof of the deep
case. In the top changing coefficient band
\(\ell=k-1\), use the phases \(b\in[1,p-1]\)
above and write \(L=p^{v-k}m\).
The geometric zeroth moment is zero and the
first moment is \(L/(r-1)\), by telescoping.
All higher moments \(\sum_{h<L} r^h h^i\) are
divisible by \(p^{v-k}\): group \(h\) by residue
modulo \(p^{v-k}\), and use the zero sum of the
remaining \(m\) Teichmüller powers. The finite
inverse series for \(1/(b+ph)\) then gives the
leading row
\(-pL/[b^2(r-1)]\) modulo \(p^{v-k+2}\).
All lower coefficient bands have at least two
more powers of \(p\). Writing
\(T=\eta^{p^{k-1}}\), the reduction of
\((\Phi(r\eta)-\Phi(r))/p^{W_k}\) modulo \(p\)
is represented by
\[
 \frac{-m}{r-1}\sum_{b=1}^{p-1}
                           \frac{r^b(T^b-1)}{b^2}.
\]
The first derivative at \(T=1\) is
\(H_{p-1}(r)\) before the common nonzero
factor. If this vanishes, the second is
zero as well, since \(\sum_{b=1}^{p-1}r^b=0\)
in \(\mathbf F_p\). The third then equals
\(\sum b r^b=-r/(r-1)\ne0\), by differentiating
\((X^p-X)/(X-1)\) at \(r\in\mathbf F_p\setminus\{0,1\}\).
As \(p\ge5\), the relevant factorials are units
and \(R<p-1\). The fractional valuation
\(R/(p-1)\) is smaller than the next coefficient
error. Hence when \(d>W_k\), a nonzero unit times
\(p^{W_k}(T-1)^R\) leads.
The norm of \(T-1\) on the \(k\)-th layer is
\(p^{p^{k-1}}\), and the leading residue unit
is raised to \(e_k\), giving 1. In the
scalar case the leading unit similarly raises
to 1. The regular and identity factors give
the same product as in the shallow case.

This absorbs every *local* Band-2 zero,
including the deepest wild layer, into one
finite Teichmüller evaluation and an explicit
threshold parity. It does not guarantee that
any particular prime has nonsquare local output.

## 3. Higher fresh digits and compressed exact evaluation

At precision \(p^k\), use levels
\(0\le j\le\min(a,k-1)\).
Level \(j\) consists of \(p^j r^h/h\) with
\(1\le h\le N_j=\lfloor n/p^{a-j}\rfloor\),
\(p\nmid h\). Split \(h=s+pb\).
To precision \(p^{k-j}\), expand
\((s+pb)^{-1}\) by the finite geometric
inverse series; then only moments
\(\sum_{b<L} b^t r^b\) are needed, with
\(t<k-j\). There are only two possible
lengths \(L\) per level. Concatenating
two lengths uses
\[
 M_t(A+B)=M_t(A)+r^A
     \sum_{j=0}^{t}\binom tj A^{t-j}M_j(B).
\]
Hence the moments cost logarithmically many
concatenations and the row iteration runs over
only \(p-1\) units per level, not over all
\(N_j\) terms. The independent direct checker
replays the same residues without compression.

More precisely, if the preceding prefix is
\(N_{j-1}=B\), write \(N_j=pB+c_j\).
At precision \(p^{j+1}\) the fresh digit changes
the value by exactly
\(p^j(-2)^B H_{c_j}(-2)\), in addition to a
constant depending on the earlier prefix.
If the preceding valuation is at least \(j\),
the equation for it to persist one digit deeper
is a translate of a single partial logarithm
\(H_{c_j}(-2)=C\). No two solutions can be
adjacent. Two solutions exactly two apart
would require
\[
 \frac1{c+1}-\frac2{c+2}=0,
\]
hence \(c=0\). Thus at most \(1+\lfloor p/3\rfloor\)
choices of the fresh digit can keep the lift
zero at each step. This is a constraint on
digit branching, not a pointwise proof about
a fixed prescribed square root.

## 4. Exact actual witnesses and a locally square obstruction

The replay checks the actual Q3 prime-square
zero cases \(25,6889,212521\) at \(11,2657,99577\)
with first depths one. These are checked instances
of the mechanism, not asserted new degree coverage.
Independent exact examples use:
- \(675^2,p=11\): first digit zero, depth 2,
  divided unit 5, normalized discriminant unit
  6 (a nonresidue).
- \(1895^2,p=11\): first digit zero, depth 2,
  divided unit 7, normalized discriminant unit
  9, locally square. This refutes the tempting
  assertion that every Band-2 zero is a witness.
  The ordinary Band-2 nonresidue at 109
  separately proves its nonsquareness.
- \(2565^2,p=19\): \(v_p(n)=2\), exact depth one
  on all \(19^2\) wild copies. No tame-only
  argument is used for this case.
- \(10659^2,p=19\): \(v_p(n)=2\), depth 2 and
  normalized unit 3, a nonresidue.
- \(324481^2,p=59\): first two digits zero,
  depth 3 and exact divided digit 42.

There is also exact stability under multiplying
the degree by \(p^{2h}\). The prefixes through
level \(j\le a\) are unchanged; to precision
\(p^{a+1}\) the only change for \(h\ge1\) is
removing the original constant \(p^a\).
The wild threshold list counted down from
the top layer begins at \(a-v+2\) and increases
by two. When the depth is at most \(a\), the
number of deep layers stays fixed even as
the number of layers increases. Thus if
\(v_p(\Phi(r)-p^a)\le a\), its depth, unit and
local discriminant squareclass persist in all
descendants. The odd-return
sequence meets strict Q3 infinitely often by
irrationality of \(\log_2(p^2)\).
This proves both infinite rescued examples and
an infinite locally square obstruction for this
single prime, not a selector for every degree.

## 5. Verification and next obligation

Replay `python3 Yamamura/Research/check_band2_zero_digit.py`
with the standard library, and
`python3 Yamamura/Research/check_band2_wild_replay.py`
with python-flint 0.9.0.
The latter independently replays the exact
integer resultant at \(25,p=11\), the explicit
Eisenstein basis of each actual root-of-unity
layer at three ramified degrees, and **synthetic**
constant perturbations at the uniform-depth edge
and in the deep regimes of angular orders 1 and 3.
Lean covers the finite digit and moment algebra;
the p-adic/root/discriminant bridges are written
mathematical proofs. Fixed target and endpoint
are not altered.

For the unrestricted odd-square core, the first
remaining obligation is still a pointwise
selector or another structural proof for degrees
where all Band-2 options are actually square
(after both nonzero and zero cases are evaluated). The tighter zero test
should feed the existing conditional Galois
endpoint only after that obligation is discharged.
