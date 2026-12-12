# Independent actual squareclasses across a two-prime conductor grid

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7648520321).
This combines the fixed-reference prime placement of #738 with the
private-valuation method of #741. The new claims are simultaneous
freedom for genuinely mixed conductor layers and a construction
that avoids both auxiliary degree primes at once. Neither input
factorization of a prescribed degree nor uniformity in the first
prime is assumed.

## Statement

Fix a positive odd square \(m\), positive integers \(a,b\), and a
finite set of rational primes \(S\). There are arbitrarily large
first primes \(p\nmid m\) such that for each such fixed \(p\) there
is a set of second primes \(s\nmid mp\) of positive lower density
relative to the primes, with the following properties:

* \(n=mp^{2a}s^{2b}\) is strictly in the third binary quartile,
  \(6\cdot 2^{\lfloor\log_2 n\rfloor}\le 4n<
  7\cdot 2^{\lfloor\log_2 n\rfloor}\).
* For \(0\le i\le 2a\), \(0\le j\le 2b\), group the actual
  \(A_n=L_nF_n\) cyclotomic resultants at conductors \(dp^is^j\),
  \(d\mid m\), excluding conductor 1. The \(K=(2a+1)(2b+1)-[m=1]\)
  nonempty groups have independent rational squareclasses.
* Each group is a unit at every prime of \(S\) and every prime of
  the degree.

In particular every nonempty collection of these groups has a
surviving odd rational valuation outside \(S\) and the degree
primes. There are at least \(K\) distinct primes with independent
valuation rows. The product over the whole grid has the squareclass
of the discriminant: \(n-1\) is even and the square-degree prefactor
in the odd-degree discriminant formula is a square. This statement
does not require, or imply, that a witness exceeds the varying
degree. It gives neither density among ordered pairs of primes nor
the result for an arbitrary prescribed degree.

## 1. Which fixed integers control mixed cells?

Write \(U_{ij}=mp^is^j\). The cell polynomial is the product of
\(\Phi_d(X)\) over the conductors in that cell. The base cell is
\((X^m-1)/(X-1)\); the two axes are quotients of successive powers
\(X^{U_{ij}}-1\). In an interior cell it is
\[
 B_{ij}(X)=
 \frac{(X^{U_{ij}}-1)(X^{U_{i-1,j-1}}-1)}
 {(X^{U_{i-1,j}}-1)(X^{U_{i,j-1}}-1)}.
\]
This is a polynomial identity by cancellation of conductor
divisors. All retained cell polynomials are monic of even degree
with constant term 1.

Take an auxiliary prime \(r>5\) with \(r\nmid mps\). Put the eventual
degree in Band 2 there: \(2r^e\le n<3r^e\), with \(e\ge1\).
Then \(r^eF_n\bmod r=(X+X^2/2)^{r^e}\), because only the
\(r^e\)-multiple coefficients survive and Frobenius fixes the
coefficients. The residual LCM unit is raised to even degree in
each resultant. With \(B\) any cell polynomial,
\(\operatorname{Res}(B,X+X^2/2)=2^{-\deg B}B(-2)\).
Thus the character of the actual LCM-cleared resultant is that of
\(B(-2)\), and it is nonzero whenever that evaluation is nonzero.

Impose \(p\equiv3\pmod{r-1}\) and \(s\equiv5\pmod{r-1}\). Put
\(x=2^m\); since the exponents on \(-2\) are odd the two signs in
each axis quotient and all four in an interior quotient cancel.
The base cell gives \((x+1)/3\) of squareclass \(3(x+1)\).
Every other character is that of exactly one atom
\[
 C_{ij}=\Phi_{2\cdot3^i5^j}(x).
\]
Indeed \(x^{3^i5^j}+1=\prod_{u\le i,v\le j}\Phi_{2\cdot3^u5^v}(x)\).
The axis and interior divisions isolate one factor by the
same cancellations. Avoid the finitely many primes dividing
\(x+1\) or any retained atom to justify all the divisions.

## 2. Private rational valuations for the entire grid

For an odd prime \(\ell\notin\{3,5\}\) dividing an atom,
the multiplicative order of \(x\bmod\ell\) is the atom's
index. Indeed the polynomial \(X^t-1\) at \(t=2\cdot3^i5^j\)
is separable in that characteristic, so the factors for
the proper divisors cannot share a root. This proves the
privacy of any such \(\ell\), including against the base
cell (whose order, outside 3, is 2).

To show an odd private valuation exists, write
\(y=x^{3^{\max(i-1,0)}5^{\max(j-1,0)}}\).
The atoms on the first and second axis, and in the interior,
are respectively \(\Phi_6(y),\Phi_{10}(y),\Phi_{30}(y)\).
For \(y\ge8\) these are all \(1\bmod8\). If every exponent
outside 3 and 5 were even, the squarefree part would be one of
\(1,3,5,15\); the residue forces it to be 1. In fact none is a
square:

* \(y^2-y+1\) is strictly between \((y-1)^2\) and \(y^2\).
* \(y^4-y^3+y^2-y+1\) lies strictly between \(W^2\) and
  \((W+1)^2\), \(W=y^2-y/2\); the two differences after
  multiplying by 4 are \(3y^2-4y+4\) and \(5y^2\).
* \(P=y^8+y^7-y^5-y^4-y^3+y+1\) lies strictly between
  \((V-1)^2\) and \(V^2\) when \(16\mid y\),
  \(V=y^4+y^3/2-y^2/8-7y/16>1\).
  The lower and upper gaps, multiplied by 256, are respectively
  \(364y^4-28y^3-113y^2+32y\) and
  \(148y^4+284y^3+49y^2-256y-256\).
  Both are positive for \(y\ge2\), using \(y^2\ge2y\) and
  \(y^3\ge4y\). At \(y=8\), \(4340^2<P<4341^2\).
  The only other possible smaller \(y\) is 2.

At \(y=2\) the three atoms are 3, 11 and 331; only the first
is exceptional, and occurs precisely at \((m,i,j)=(1,1,0)\).
For \(m>1\) the base seed \(3(x+1)\equiv3\bmod8\) has even
3-adic valuation \(2+v_3(m)\) by the elementary lifting-the-exponent
identity at 3. If it lacked a private odd prime, its squarefree
part would be 1 or 5, impossible.

We can now realize *any* desired row of quadratic signs in a
single reduced residue class for \(r\). Require \(r\equiv2\bmod3\)
and \(r\equiv2\bmod5\). Choose \(r\bmod4\) to set the character
of 3 when that exceptional atom occurs (choose either otherwise).
Fix nonzero residues at the remaining prime factors, and assign
the residue at each private odd prime to produce the requested
sign, using quadratic reciprocity with the already fixed
\(r\bmod4\). The CRT is consistent. Take one such class for
each row of the identity table, or for any finite table desired.

## 3. Scheduling the probes and eliminating ramified primes

Augment \(S\) by 2 and the primes of \(m\). There are arbitrarily
large nonintegral reference sizes \(X_*\) strictly inside Q3
and Band 1 at all these primes: take bounded-gap near-zero
returns of \(t\mapsto(t/\log\ell)_\ell\bmod1\) in its compact
orbit closure and shift by \(\log(13/8)\). Each open reference
window permits a nonintegral size. At one sufficiently large
\(X_*\), find distinct \(r_i\in(X_*/3,X_*/2)\) in the preceding
fixed progressions by the prime number theorem in arithmetic
progressions. Avoid the finite bad list. All probes have
strict Band 2 at this same reference size. The fixed modulus
\(M=\operatorname{lcm}_i(r_i-1)\) is coprime to 15.

One nonvanishing observation works for a different leading digit
at each ramified prime. For \(d\ge1\), write
\(H_d(X)=\sum_{j=1}^d X^j/j\). On the closed unit disc,
\(H_d(z)/z\), interpreted as a polynomial at zero, has no zeros:
if \(a_j=1/(j+1)\), then
\((1-z)\sum_{j=0}^{d-1}a_jz^j=a_0-\sum_{j=1}^db_jz^j\) with
\(b_j=a_{j-1}-a_j>0\) for \(j<d\), \(b_d=a_{d-1}>0\) and
\(\sum b_j=a_0\). Taking real parts would force
\(\operatorname{Re}z=1\) from \(b_1>0\), and the value at 1 is
positive. Consequently \(X^m-1\) and \(L_dH_d\) have nonzero
integer resultant even when \(d\) is not a multiple of \(m\).

Set \(d=\lfloor X_*\rfloor\). Choose arbitrarily large primes
\(p>X_*\), \(p\equiv3\bmod M\), avoiding the prime factors of
the preceding resultant. Fix any such \(p\). Add the probe
clocks and the \(p\)-clock before taking simultaneous returns
to a small neighborhood of the reference vector. The shifted
return times have bounded gaps and contain windows of fixed
positive width. For \(n=\exp(t)\) all desired earlier bands
hold and the normalized leading digit at \(p\) is \(d\):
at reference size the fractional log phase gives \(X_*\) since
\(X_*<p\). The bands then persist by openness in that phase.
Under \(t=\log m+2a\log p+2b\log s\) these give fixed-width,
bounded-gap log windows for the progression \(s\equiv5\bmod M\).
For every sufficiently large upper bound \(Y\), one full window
lies within a fixed multiplicative distance below \(Y\);
PNT in this fixed AP supplies \(\gg Y/\log Y\) primes there.
This proves positive lower relative density for this fixed \(p\).

Restrict to \(s>\max(p^d,mp^{2a})\). In characteristic \(p\),
a nonzero root of the digit polynomial \(H_d\) lies in some
\(\mathbb F_{p^h}\), \(h\le d\), so its order is smaller than
\(s\). If it is an \(n\)-th root its order divides \(ms^{2b}\),
hence divides \(m\), excluded by choice of \(p\). In
characteristic \(s\), the digit is \(mp^{2a}<s\); exclude the
finitely many factors of
\(\operatorname{Res}(X^{mp^{2a}}-1,L_{mp^{2a}}H_{mp^{2a}})\).
That resultant is nonzero by the same nonvanishing observation.
At each prime in \(S\) or dividing \(m\), Band 1 reduces to a
power of \(X\) and the cell polynomials have unit constant terms.
In all cases the LCM normalization is a unit times the indicated
Frobenius-powered digit polynomial, so this checks the actual
packet resultants, even when conductor roots are repeated.

The auxiliary sign matrix now detects every nonempty cell product.
The parity vectors of prime valuations therefore have rank \(K\);
linear algebra chooses \(K\) distinct actual rational primes
outside the excluded set. This step does not confuse an auxiliary
probe carrying a quadratic character with the prime furnishing
the odd valuation.

## Evidence and remaining target

Run python3 Yamamura/Research/check_two_prime_packet_grid.py
(Python 3.12, python-flint 0.9.0, SymPy 1.14.0). It gives 198
direct finite-field checks of the actual stationary resultants;
three rank 8/9/9 controls for cores 1/9/25 use exact bands,
geometric ratios, modular formulas and recursive primality
certificates. A separate smaller control \(m=9,p=13,s=68659\)
has unequal digits \(4,1521\) with unit resultants at both
degree multipliers. The large controls do not claim the two
ramified checks; those checks belong to the construction and
the separate control. Lean independently checks the gap
inequalities and the rank-8 and first rank-9 arithmetic
certificates; it does not check the written infinite
prime-distribution or discriminant argument.

For a replay of the kernel arithmetic, run
lake env lean Yamamura/Research/TwoPrimePacketGrid.lean.
The first unresolved goal is still to prevent total parity
cancellation for a prescribed degree; here the construction
would fail if neither multiplier could be put in an AP.
In particular a product of mixed seeds should not be replaced
by the product of its two axis seeds: the exact atom is
\(\Phi_{30}\), with its own private divisor.
