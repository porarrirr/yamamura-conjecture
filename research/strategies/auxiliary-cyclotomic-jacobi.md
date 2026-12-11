# An unfactored Jacobi certificate for completely split odd upper support

Parent #1 (exploration/target). Related to #623/#660 (no order jump),
#687 (parity without full norms), #689 (unit reciprocity). This is
a certificate for a specified degree, not a universal rational
discriminant criterion.

## Inputs and split ramification correction

Let \(q\ge5\) be prime, \(n=q^2\) in strict dyadic Q3,
\(d=q^2\), \(K=\mathbb Q(\zeta_d)\), \(L=\operatorname{lcm}(1,\dots,n)\),
\(A(X)=L F_n(X)\), and \(M=2^{\lfloor\log_2 n\rfloor}\).
Choose a positive integer \(t\equiv2\bmod4\), \(q\nmid t+1\).
For \(a\in G=(\mathbb Z/d)^\times\) put
\[
 \beta_a=1+t\zeta_d^a,\qquad
 N=\Phi_d(-t)=\frac{(-t)^{q^2}-1}{(-t)^q-1}>0,\qquad
 z_a=(-t)^{-a^{-1}}\pmod N .
\]
Here inversion of \(a\) is modulo \(d\); all modular exponentiation
is in the integer ring, not in a selected factor of \(N\).
The primitive polynomial \(\Phi_d\) is reciprocal and even degree,
so \(N=N_{K/\mathbb Q}(\beta_a)\). For every \(p\mid N\) we have
\(p\ne 2,q\), and \(-t\) has exact order \(d\) modulo \(p\).
Indeed a root of \(\Phi_d\bmod p\) then has exact order \(d\).
Thus \(p\) is completely split and has exactly one place
with \(v_P(\beta_a)>0\); that place evaluates \(\zeta_d\) at
\(z_a\), and its depth is \(v_p(N)\).

For each required orientation assume \(\gcd(A(z_a),N)=1\).
Failure already gives actual split support at a divisor of \(N\),
but alone not odd depth. At a good orientation define
\[
 J_a=\left(\frac{A(z_a)}{N}\right).
\]
This one **ordinary Jacobi symbol** equals the product of all
tame Hilbert contributions from positive \(\beta_a\)-depth,
where the actual \(A\) is a unit. It does not require factoring
\(N\) or computing a harmonic resultant. The other odd-place
contributions are unit characters of \(\beta_a\), raised to the
actual harmonic depths. At \(q\) both quantities are units:
\(q^2 F_n\equiv1\) at the ramified place, and \(\beta_a\equiv1+t\).

## Nonconstant dyadic word and the filtering identities

At 2 use the local unit calculation of #689:
for a Teichmüller unit times \(1+2u\), \(\lambda\) is \(\bar u^2\),
and unit Hilbert bits are traces of the product of the two
\(\lambda\)'s. Removing the root-of-unity monomial gives
\(\lambda(A)=c+\zeta^M+\zeta^{-M}\) for a rational bit \(c\), while
\(\lambda(\beta_a)=\zeta^{2a}\). Thus the total dyadic bit is
\[
 \eta(a)=c_d(2a+M)+c_d(2a-M)\pmod2,\qquad \eta(a)=\eta(-a),
\]
where \(c_d\) is the Ramanujan sum. The scalar contribution
\(c\,c_d(2a)\) vanishes since \(d=q^2\), \(a\) is a unit.
Here \(c_d(u)\) is odd exactly when \(q\mid u\) but \(d\nmid u\).

For an odd rational prime \(p\), let \(V_p(a)\) be its product of
unit-character bits at the places of odd depth of \(A\) where
\(\beta_a\) is a unit (multiplicative sign notation below).
Reciprocity gives
\[
 \prod_p V_p(a)=(-1)^{\eta(a)}J_a.
\]
If \(p\) is not split then no \(\beta_a\) vanishes, and
\(V_p(pa)=V_p(a)\) by residue Frobenius. This is where a difference
can kill an entire nonsplit column without computing it.

The upper actual harmonic support has **no order jump** from \(q\)
to \(q^2\), as in #660. A short proof for this precise case:
if \(p>n\), \(x\) has order \(q^2\), \(y=x^q\) and the order jumps,
\(1,x,\dots,x^{q-1}\) are independent over \(\mathbb F_p(y)\).
A zero of \(F_n(x)\) forces
\(\sum_{k=0}^{q-1} y^k/(qk+i)=0\) for each \(i=1,\dots,q-1\).
The rational function \(\sum_k y^k/(T+qk)\) has after clearing
denominators a numerator of degree at most \(q-2\), since
\(\sum y^k=0\). Its value at \(T=0\) after clearing is
\(\prod_{k=1}^{q-1}qk\ne0\), and none of the \(q-1\) candidate zeros
is a pole; a contradiction. If \(p<n\), the leading harmonic band
\(b=\lfloor n/p^e\rfloor\) satisfies \(b<q\): for \(p<q\), \(b<p\);
for \(p>q\), \(e=1\). Its nonidentity root polynomial has degree
\(b-1<q\), so an order-jump Frobenius orbit cannot fit.

For each odd prime \(\ell\mid q-1\) pick an order-\(\ell\) shift
\(h_\ell\in G\), and let \(\mathcal H\) consist of all products
of distinct chosen shifts, including 1. Differences are applied
by multiplying signs at \(a\) and \(h_\ell a\). They commute.
For \(a_0=(M+q)/2\bmod d\) the summed direct dyadic bit is 1:
only the empty product has \(2a_0 h\equiv\pm M\bmod q\), and its
difference \(2a_0-M=q\bmod d\) is nonzero. Reduction modulo \(q\)
of the shift products is injective, and their odd-order subgroup
cannot contain \(-1\).

With all the indicated coprimality tests passed, the rules are:

* If \(\prod_{h\in\mathcal H} J_{a_0h}=+1\), at least one
  \(p\) contributes an odd upper ideal depth and has 2-power
  Frobenius order modulo \(d\). The odd shifts kill every order
  with odd divisor, because the order does not jump.
  If \(q\equiv3\bmod4\), this means \(p\equiv\pm1\bmod d\) and
  \(p\ge 2n-1\).
* If \(\prod_{h\in\mathcal H} J_{a_0h}J_{-a_0h}=-1\), at least
  one \(p\equiv1\bmod d\) contributes an odd upper ideal depth;
  in particular \(p\ge 2n+1\). The added inversion difference
  kills **every even-order Frobenius column**, and also cancels
  the dyadic bit. In this case the nontrivial right-hand side is
  entirely the explicitly computed primitive Jacobi correction.
  If desired, include an order-\(q\) shift as well to avoid
  invoking the no-jump proof for this inverse rule; the smaller
  computation in the replay uses no jump.

The conclusion selects actual odd valuations; the test cannot
permit an unmarked singularity of even depth to stand in for one.
It does not imply that the number of odd roots at its selected
\(p\) is odd, nor does it prevent cancellation with conductor \(q\).

## Screen out cross-conductor and paired-place cancellation

One can deliberately make any prescribed finite set of odd
rational primes invisible: require \(p\mid t\) for every prime
on that set. At those primes every \(\beta_a\) reduces to 1, so
both its ramification and its unit-character contribution vanish.
This does not require knowing the other primes or any valuations.

Let \(U=N_{\mathbb Q(\zeta_q)/\mathbb Q}A(\zeta_q)\), and let
\(V=N_{K/\mathbb Q}A(\zeta_d)\). Both are odd and nonzero by the
dyadic unit calculation. In the integral monogenic ring
\(\mathbb Z[X]/(\Phi_d)\) take the integral element
\[
 B=V\,A^{-1}\bmod\Phi_d,\qquad C=\operatorname{gcdcoeff}(B)>0.
\]
Multiplication by \(B\) is the adjugate of the multiplication
matrix for \(A\): this holds over \(\mathbb Q\), and its first
column shows integrality. At any split prime, that matrix
diagonalizes on the primitive roots. Hence \(p\mid C\) if and
only if at least two distinct upper places have positive depth:
adjugate zero is equivalent to corank at least two, and
multiplication by \(B\) is zero iff \(B=0\) modulo \(p\).
In particular \(C\) is odd since \(V\) is odd. This screen uses
only exact integer/rational arithmetic, not factoring \(V\).
A smaller screen is \(C\gcd(U,V)\): any selected upper prime\nalready divides \(V\), so this excludes precisely the relevant\nlower support. The supplied anchors use \(UC\).

Now impose \(UC\mid t\). If the **inverse rule** passes, the
selected split prime cannot divide \(U\) or \(C\), so its only
positive upper depth is an odd one, and the lower depth is zero.
The rational discriminant at this \(p\) has odd valuation
because its squareclass is \(UV\). This is a complete
factorization-free noncancellation certificate for a specified
degree with a good \(t\), not just a projected valuation.

Conversely, if there is a fully split odd upper singleton
with no lower support, some admissible screened \(t\) passes.
Let \(p\) be such a prime and \(x\) its stationary residue root.
The inverse projection at this one \(p\) evaluates the quadratic
character of
\[
 \prod_{a\in a_0\mathcal H\ \cup\ (-a_0\mathcal H)}(1+T x^a)
\]
at \(T=t\): its roots are distinct because the exponent products
are distinct modulo \(d\) and \(x\) is primitive. Its degree \(k\)
satisfies \(k=2\cdot2^{\omega_{\mathrm{odd}}(q-1)}\le q-1\).
The quadratic [Weil bound](https://pmc.ncbi.nlm.nih.gov/articles/PMC1079093/)
shows that some residue \(t\bmod p\) gives character \(-1\),
since \(p-k>(k-1)\sqrt p\) for \(p>q^2\).
Use CRT to realize that value, require \(t=0\) modulo every
other upper support prime, every lower support prime and \(q\),
and \(t\equiv2\bmod4\). Multiples of \(UC\) at primes other
than \(p\) can be included to full exponent. The positivity
of \(t\) is no obstacle. After this CRT only the one chosen
split prime contributes, and all the tested Jacobi symbols
are nonzero: at \(p\) each corresponding \(\beta\) is a unit
at the unique singular upper place, and at all other upper
support primes \(\beta\equiv1\). This proves an equivalence
with private odd singleton support, not its universal existence.

## Exact controls and residual obligation

The inverse rule succeeds at actual strict-Q3 degrees
\(q^2\) for \(q=5,7,29,41,59,83,113\). For example at
\(113^2\), \(t=2\), the direct row \((1,-1)\) is inconclusive
but the inverse row is \((1,1)\), proving completely split odd
upper support above \(2n\) from a 12,656-bit composite modulus
without its factorization. At \(7^2,t=2\), both rules are
inconclusive, whereas \(t=10\) certifies both. These are actual
existence statements at those degrees; they are not a search
of candidate witness primes. No prime identity or rational
noncancellation is inferred by the unscreened rows.

For the screened rule, exact adjugate content is \(C=1\) at
\(q=5,7\), and the inverse test succeeds with \(t=2|U|\) at
\(q=5\) and \(t=10|U|\) at \(q=7\). These **do** give complete
rational nonsquare certificates. At \(q=5\), multiply \(t\)
also by the three known upper odd primes \(4572551,19970551,343274051\)
and choose \(t=10|U|\) times their product. The inverse row
still succeeds (4,304-bit modulus), forcing a different private
odd rational prime without identifying or factoring it.

    python3 Yamamura/Research/check_auxiliary_cyclotomic_jacobi.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The unscreened part uses only modular Horner evaluations and Jacobi\nsymbols using the exact composite modulus; the screened anchors use\nexact norm and adjugate arithmetic, still without factoring either norm. The small anchors independently compare literal
Horner and SymPy. Lean checks the geometric modulus algebra, column
differences, inverse-sign transfer and an arithmetic dyadic control.
The finite-field, ramification, and Hilbert reciprocity statements
are written mathematics.

**First open goal:** find a universal choice of auxiliary \(t\) or
prove a rational noncancellation criterion on the selected split
upper support. The auxiliary Jacobi correction can absorb an entire
direct row, so negative evidence at one \(t\) does not settle another.
