# Exact collision filtration of the primitive trace norm

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7565684071)),
#478/#479/#482/#484/#485. Mathematical research, exploration. This works
on the actual trace coefficients, for prime powers and composites without
a fixed residue degree or a common imaginary field.

## 1. The primitive norm is the order of a module

Let \(n>1\) be odd and write \(N=(n-1)/2\),
\(A=L F_n\), \(B=X^{n+1}A(X^{-1})\). At each nonidentity
\(n\)-th root \(z\), put \(y=z+z^{-1}\) and
\[
 P(y)=z^{-(n+1)/2}(A(z)+B(z)),\qquad
 (z-z^{-1})D(y)=z^{-(n+1)/2}(B(z)-A(z)).
\]
Let \(Q\) be the monic polynomial of the \(N\) distinct traces, and
\(K=\mathbb Q[Y]/(Q)\). Its maximal order is
\[
 \mathcal O=\prod_{d\mid n,\ d>1}\mathbb Z[\zeta_d+\zeta_d^{-1}].
\]
Indeed the cyclotomic integer basis theorem gives
\(\mathcal O_{\mathbb Q(\zeta_d)}=\mathbb Z[\zeta_d]\).
Over \(\mathbb Z[y_d]\), the latter has basis \(1,\zeta_d\):
use \(\zeta_d^2=y_d\zeta_d-1\) for spanning, and linear
independence over the real subfield. Complex conjugation fixes
\(a+b\zeta_d\) exactly for \(b=0\).
In particular we use the product power basis from the monic conductor
trace polynomials \(Q_d\), not the potentially nonmaximal order
\(\mathbb Z[Y]/(Q)\) at primes dividing \(n\).

Set \(U=P^2\), \(V=(Y^2-4)D^2\), \(H=U-V\), and
\(I=U\mathcal O+V\mathcal O=U\mathcal O+H\mathcal O\).
At each real embedding \(H=4|A(z)|^2>0\). For nonvanishing,
\((1-X)F_n=1-\sum_{j=2}^n X^j/(j(j-1))-X^{n+1}/n\);
the positive weights in the subtracted sum total 1, and on the unit
circle equality requires \(z^2=z^3=1\).

Write \(E(T)=\operatorname{Norm}_{K/\mathbb Q}(TU-V)\),
\(c=\operatorname{cont}E\), \(E_0=E/c\). This is the reversed primitive
pencil of #479/#485. Then, at **all primes**, including the ramified ones,
\[
 \boxed{c=[\mathcal O:I],\qquad
 E_0(1)=|I/H\mathcal O|
       =|\mathcal O/(H\mathcal O:U)|.}
\]
To prove the content claim, fix \(p\) and a prime of conductor component
with normalized uniformizer valuation \(w\), ramification \(e\) and
residue degree \(f\). Among the geometric norm factors it contributes
\(ef\) linear forms, each with \(p\)-Gauss valuation
\(\min(w(U),w(V))/e\). Gauss valuations add on the product (divide
each factor by an element of the minimal coefficient valuation and
reduce the now nonzero polynomials in the residue field). The term is
therefore \(f\min(w(U),w(V))\), exactly the index exponent of \(I\).
The index identity uses \([\mathcal O:H\mathcal O]=E(1)>0\);
the colon quotient follows by multiplying by \(U\) modulo
\(H\mathcal O\). Under #479's reduction, for odd square \(n\),
the squareclass of the target is consequently \(R|I/H\mathcal O|\),
with explicitly known \(R\mid n\).

## 2. Exact geometric collision and an inexpensive sufficient test

Let \(d_1\mid\cdots\mid d_N\) be the positive integral Smith invariants
of \(I/H\mathcal O\), with units padded, and let \(D_*=\prod_i d_i\).
For \(p\nmid n\), the maximal order is unramified and the \(p\)-component
of the module splits into \(f\) copies of \(\mathbb Z/p^k\mathbb Z\)
for each trace place (residue degree \(f\)), with
\[
 k=w(H)-\min(w(U),w(V)).
\]
This follows by multiplying the localized ideal by the inverse of
its local uniformizer power and choosing an integral unramified basis.
More generally at a place of ramification \(e\), if \(k=ae+b\) with
\(0\le b<e\), its block has \(bf\) elementary factors of exponent
\(a+1\) and \((e-b)f\) of exponent \(a\). Indeed the quotient by
\(p^j\) of the local module has size \(p^{f\min(k,ej)}\); first
differences determine the elementary exponents. This statement about
the module does not turn ramified repeated reductions into distinct
geometric roots.
Off \(2n\), these are exactly the geometric primitive depths in #485;
in particular this counts a degree-\(f>1\) orbit \(f\) times, rather than
misidentifying it as one linear sector. Thus:

* **At least two active geometric trace roots** at \(p\nmid 2n\)
  if and only if \(p\mid d_{N-1}\) (take 1 when \(N=1\)).
* The **combined pair-minimum budget** is exactly
  \(\Omega=\prod_{i=1}^N d_i^{N-i}\): for every good prime,
  \(v_p(\Omega)=\sum_{i<j}\min(k_i,k_j)\). In ascending order the
  \(i\)-th depth occurs as the minimum in \(N-i\) pairs.
  The prime-to-\(2n\) part of \(\Omega^2\) divides
  \(\operatorname{Disc}(E_0)\) by the wedge argument of #485, on Q3.
* The **exact singleton component** is the part of \(D_*\) prime to
  \(2n(D_*/d_N)\). No polynomial discriminant, and not even the second
  Smith invariant, is needed to isolate it.

There are two alternatives to a full Smith reduction:

1. \(d_N\) is the least positive integer \(d\) for which \(dU/H\in\mathcal O\).
   Indeed \(U\) generates \(I/H\mathcal O\) **as an \(\mathcal O\)-module**,
   so the integer annihilator is precisely this denominator in the
   product integral basis. Compute it by one rational polynomial
   inversion per conductor and an lcm of reduced coefficient denominators.
2. The exact same singleton support is detected by the gcd
   \(\gcd(D_*,E_0'(1))\) outside \(2n\). At an active root the normalized
   linear factor has a unit slope; modulo a good prime the derivative of
   the product is nonzero precisely when there is one marked root at 1.
   More explicitly, for \(\rho=B/A\bmod\Psi_n\),
   represented in degree less than \(n-1\),
   \[
     \frac{E_0'(1)}{E_0(1)}=\operatorname{Tr}_{K/\mathbb Q}(U/H)
       =\frac{n-1+n\rho(0)-\rho(1)}4.
   \]
   At a trace, \(U/H=(2+\rho(z)+\rho(z^{-1}))/4\); sum over the trace
   points and use \(\sum_{z^n=1,\ z\ne1}\rho(z)=n\rho(0)-\rho(1)\).
   The reduced denominator of this rational trace divides \(D_*\);
   removing the support of their quotient, and of \(2n\), recovers the
   singleton component. This route needs one rational inversion and no
   polynomial interpolation when \(D_*\) is supplied independently.

If the singleton component is nonsquare, then so is the target:
choose an odd-valuation prime in that component, which has one active
geometric trace in all conductors together and does not divide \(2n\).
This is a sufficient criterion, not a universal proof that there is such
a prime. If the singleton component is square, there can still be a
witness at a multi-trace or ramified prime; this computation must not
return a false global square claim.

A cheaper sufficient test does not calculate the content at all. Let
\(W=E(1)=2^{n-1}\operatorname{Res}(\Psi_n,A)\) and let \(b\) be
the reduced denominator of the rational trace in method 2. Then
\(b\mid D_*\mid W\), and for every \(p\nmid 2n\) dividing \(W\),
\[
  v_p(W/b)=0
  \quad\Longleftrightarrow\quad
  v_p(c)=0\text{ and exactly one geometric trace is active at }p.
\]
This is because \(W/b=c(D_*/b)\) is a product of positive
integers. Taking the part of \(W\) prime to \(2n(W/b)\)
therefore returns precisely the singleton component with
content primes deleted. Its nonsquareness again proves the target
nonsquare. It requires just one ordinary resultant and one rational
inversion. Alternatively replace \(b\) by \(d_N\) itself:
the resulting singleton part away \(2n\) is unchanged, although
the two denominators need not agree at a multi-trace prime.
The latter variant uses rational inversions in the separate real
conductor fields; for example invoke it with `--raw 441 --annihilator`.
At degree 441 both methods produce the same nonsquare 279393-bit
singleton component. In a representative local replay the
product real-field inversion path took about 15 seconds,
compared with about 109 seconds for the full complex inversion. If one strips the support of \(L\) too, any witness has
\(p>n\), where the original polynomial is integral; exactly one
simple root of its derivative is also a root of the polynomial.
The corresponding repeated root of the reduction is double.

The same lattice gives an exact **higher-rank hierarchy**, so it is
not necessary to assume that every witness is a singleton. If
\(G_j=d_Nd_{N-1}\cdots d_{N-j+1}\), with \(G_0=1\), then
\(G_j\) is the lcm of the denominators of all minors of order at most
\(j\) of the multiplication matrix of \(U/H\) in the integral basis.
Indeed \(H^{-1}I=\mathcal O+(U/H)\mathcal O\) is the image lattice of
the block matrix consisting of the identity and that multiplication
matrix. Locally at \(p\) its elementary exponents, relative to
\(\mathcal O\), are nonpositive. The least denominator of its
\(j\)-th exterior power has exponent the sum of the \(j\) largest
depths. The coefficients of the exterior-power generators are exactly
the minors of the block matrix; the identity block pads smaller minors.
In particular the part of \(G_j\) prime to \(2n(D_*/G_j)\) keeps
with full depth exactly those primes supported on at most \(j\)
geometric trace roots. For a prime with at most two such roots,
\(d_N/d_{N-1}\) has the same valuation parity as the target at that
prime (away \(2n\)): sum and difference agree modulo 2. The synthetic
unequal-depth control below exhibits an odd multi-trace witness that a
singleton-only algorithm necessarily discards.

## 3. The discriminant of the auxiliary pencil is itself a square on odd squares

In Q3, #485 gives \(P(y),D(y)\ne0\) and separation of the \(N\) values
\(\theta_y=V(y)/U(y)\). In particular on conductor \(d\) the value
\(\theta_y\) generates the entire real cyclotomic field over \(\mathbb Q\),
since every pair of its conjugates is distinct.
Let \(M\) have column \(j\) the coefficients of
\(U^{N-1-j}V^j\bmod Q\) for \(0\le j<N\).
Evaluation at the \(N\) traces yields a Vandermonde matrix. Taking
determinants before and after multiplying rows by
\(U(y)^{-(N-1)}\) proves
\[
 \operatorname{Disc}(E_0)
   =\operatorname{Disc}(Q)
      \left(\frac{\det M}{c^{N-1}}\right)^2,qquad
 \operatorname{Disc}(Q)=n^{(n-3)/2}.
\]
For the second formula, use
\(\Psi_n=\prod_y(X^2-yX+1)\). The product of the quadratic
discriminants is \(Q(2)Q(-2)=(-1)^N n\); each pair
resultant is \((y-y')^2\). Comparison with
\(\operatorname{Disc}(\Psi_n)=(-1)^N n^{n-2}\), obtained from
the derivative at its roots, gives the claimed positive
\(\operatorname{Disc}(Q)\). Thus for every Q3 odd-square degree,
\(\operatorname{Disc}(E_0)\) is a nonzero **integer square**.
This is not the discriminant of \(F_n\). At \(p\nmid n\),
one may equivalently compare the linear budget \(v_p(\Omega)\)
directly with \(v_p(\det M/c^{N-1})\); the latter can still include
collisions at values other than 1 and does not detect actual parity.
The second Smith invariant, in contrast, detects collisions specifically at 1.

## 4. Reproduction and remaining obligation

Run `PYTHONPATH=<python-flint> python3 Yamamura/Research/check_primitive_smith_trace.py`
with Python 3, python-flint 0.9.0 and SymPy 1.14.
The exact checks independently compare HNF/SNF, resultant interpolation,
the reduced denominator, the rational trace and the homogeneous
determinant. The three synthetic controls preserve the actual degree-49 mod-8
coefficient pattern and install depth profiles \(1\), \((1,1)\), and
\((1,2)\) at 491. The last one has odd total depth despite the collision. Pass `--raw 25 49` for the isolated no-content path on
two actual Q3 odd squares. The arithmetic/derivative core is checked in Lean; the
maximal-order and global determinant arguments above are ordinary proofs,
not claimed to be kernel formalized.

The outstanding global goal is to prove that the explicitly isolated
singleton part is nonsquare for every odd square in Q3, or to handle
degrees in which it is square via parity of the multi-trace part or the
ramified multiplier \(R\). The regrouping gives a smaller exact object
for the attempt; it does not supply uniform existence.

## Lean verification status

`Yamamura.Research.PrimitiveSmithTrace` compiles under Lean 4.36 and is kernel-checked: the local derivative filter at a marked product root — `(∏Fⱼ)′(x) = (∏_{j≠i} Fⱼ(x))·Fᵢ′(x)` — and the exact vanishing dichotomy (multiple marked factor or second vanishing factor), the sorted pairwise-minimum budget identity, and singleton-depth characterizations. Registered as graph node `primitive-smith-trace-input`. The Gauss/maximal-order argument, exact colon-quotient and denominator criteria remain partially unformalized.
