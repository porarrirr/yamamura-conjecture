# Certify all collision primes conductor by conductor

Parent #1 (exploration/target); #693 gives the trace-sign obstruction,
#694 gives the independent above-degree rational columns, and #695
explains why their simultaneous collision equations cannot just be
contradicted from the derivative. We test the **actual** constant-one
polynomial globally, including the degree primes.

Let \(G=(X^n-1)/(X-1)\), \(A=L_nF_n\), with notation as in #693.
At an odd prime \(p\nmid n\), the polynomial \(G\) is squarefree,
and the reductions of its cyclotomic factors are pairwise coprime.
Over the product ring
\(\mathbf F_p[X]/G=\prod_{1<d\mid n}\mathbf F_p[X]/\Phi_d\),
the total corank \(r(p)\) of multiplication by \(A\) is the sum
of the individual coranks \(r_d(p)\). Both \(U,V\) from #693
have that same corank because \(1-X\) is a unit there.

For each conductor take the exact norm \(V_d=\operatorname{Res}(\Phi_d,A)\).
Over \(\mathbf Q[X]/\Phi_d\) invert \(A\); write \(A^{-1}=B_d/E_d\)
in the power basis with least positive common denominator \(E_d\).
Then
\[
 C_d=\gcdcoeff(V_d A^{-1})=\frac{|V_d|}{E_d}.
\]
Indeed the integral adjugate of the multiplication matrix is
multiplication by \(V_dA^{-1}\). Therefore \(E_d\mid V_d\).
The numerator \(B_d\) has primitive coefficients: any common prime
factor divides \(E_d\) by the integral equation
\(A B_d=E_d\bmod\Phi_d\), contradicting minimality of \(E_d\).
The content formula follows. At a prime, the adjugate vanishes
iff the multiplication matrix has corank at least two, and its
first column is exactly the coordinate vector of \(V_d A^{-1}\).
Thus \(p\mid C_d\) is precisely the individual-corank-at-least-two test;
\(p\mid V_d\) is the individual-positive-corank test.

Consequently at **every** odd \(p\nmid n\), the full collision set
is the union of the prime divisors of
\[
  \{C_d:1<d\mid n\}\ \cup\
  \{\gcd(V_d,V_e):1<d<e,\ d,e\mid n\},
\]
away from the primes dividing \(n\). The first alternative is a
collision within one conductor, the second a collision between
two conductors. This also covers factors of residue degree
\(>1\), because each such singular irreducible contributes its
full degree to the corank. Neither the exact full norm nor its
large factors need to be formed. At a degree prime, use the
actual full gcds \(\gcd(G,A)\) and \(\gcd(G,(1-X)A)\) over
\(\mathbf F_p\); we never apply the tame decomposition there.

## Complete actual result at 21²

For \(n=441=21^2\) the eight conductor indices are
\(3,7,9,21,49,63,147,441\). All eight contents \(C_d\) are 1
and all 28 exact pairwise norm gcds are 1.
The largest block inverse uses degree 252, not a degree-440
inverse or a full dense trace form. At \(p=3,7\) the highest
prime powers \(243,343\) are in band 1. The actual \(A\bmod p\)
is a nonzero monomial and a unit in the critical algebra. Thus
the two coranks at these primes are \(0,1\), respectively for
\(V,U\). The replay checks both full gcds directly.

Hence the **entire odd collision support is empty** at this
actual strict-Q3 composite square. The hypothesized
\((-1,+1)\) collision products cannot hold: on the empty
support the two products are \((+1,+1)\). Equivalently the
unconditional negative odd-place sign for \(U\) in #693 must
come from an isolated odd rational valuation. Also **no**
nonsplit or cross-conductor prime can cancel at this degree:
every positive tame support is at one linear place in just one
conductor. Combining this stronger disjointness statement with
the independently computed eight nonzero above-degree block
parity vectors in #694, there are at least **eight distinct private
odd full-discriminant primes above 441**, one from each conductor.
We do not identify those primes, and the proof here does not
depend on #694 for nonsquareness itself.

For controls at \(25,49\), the same complete algorithm
respectively finds collision support \(\{31\}\) in conductor 5
only, and empty odd collision support. It also verifies the
actual rank at the degree primes in both cases.

    python3 Yamamura/Research/check_block_collision_support.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean checks the direct-sum corank implication, the denominator
divisibility algebra and the two degree-prime band bounds. The
matrix and cyclotomic linkage is written mathematics, and the
exact FLINT block inverses and gcds give the finite-degree
certificate. The remaining question is a uniform restriction
on the actual within-block or cross-block collision contents,
not this evaluation at a fixed degree.
