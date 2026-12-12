# Peel the inverse common ideal without changing the rational squareclass

Follow-up to the [prime-square parent Newton reduction](parent-newton-hasse.md),
#719, #771 and #777. Throughout \(n=q^2\) for an odd prime
\(q\), \(A=L_nF_n\), \(d=q,q^2\), and \(z=z_d\) is
primitive of order \(d\). Assume both harmonic weights
are nonzero. This is a written ideal-theoretic proof;
Lean checks the exact real-pair row operations, the
inverse-depth and ramified parity identities, and removal
of the square norm from the integer square test. It gives a new residual
norm, not a proof that it is nonsquare at every degree.

## The real common ideal and its exact index

Write \(K_d=\mathbf Q(z)\), \(K_d^+\) for the real
subfield, \(t=z+z^{-1}\), and \(A(z)=U_d(t)+zV_d(t)\).
The latter expression is obtained integrally by the
Horner update \((U,V)\mapsto(c-V,U+tV)\) for coefficient
\(c\). Since \(\mathcal O_{K_d}=\mathbf Z[z]\),
\(\mathcal O_{K_d}=\mathbf Z[t]\oplus z\mathbf Z[t]\).
Taking conjugation invariants proves
\(\mathcal O_{K_d^+}=\mathbf Z[t]\) as well.

Consider the gcd ideal
\(\mathfrak g_d=(A(z),A(z^{-1}))\) in \(\mathcal O_{K_d}\).
At every prime away from \(q\), \(z-z^{-1}\) is a unit
(because \(1-z^2\) has absolute norm \(q\)).
Subtract the generators, divide by that unit to get
\(V_d\), and subtract again to get \(U_d\). The two
ideals are equal there. At \(q\), both generating pairs
generate the unit ideal: \(A(z)\) is a unit because
\(A(X)\bmod q\) is a unit multiple of \(X^{q^2}\).
Thus, globally,
\[
 \mathfrak g_d=\mathfrak b_d\mathcal O_{K_d},
 \qquad
 \mathfrak b_d=(U_d,V_d)\subset\mathcal O_{K_d^+}.
\]
The free real-field basis \(1,z\) proves directly that
\(N_{K_d/\mathbf Q}(\mathfrak g_d)=
  N_{K_d^+/\mathbf Q}(\mathfrak b_d)^2\).
The ramified unit check is essential to this equality;
it cannot be assumed for a shifted constant.

Let \(T=\prod_{d=q,q^2}N(\mathfrak b_d)\) and
\(\mathfrak c_d=(A(z))/\mathfrak g_d\), an integral ideal.
Then
\[
 \boxed{\displaystyle
  W=\prod_{d=q,q^2} N(A(z)) = T^2 C,
  \qquad C=\prod_{d=q,q^2}N(\mathfrak c_d).}
\]
Therefore the full rational discriminant is nonsquare
exactly when \(C\) is nonsquare. The real HNF for
\(\mathfrak b_d\) needs only dimension \(\varphi(d)/2\),
without factoring any norm or constructing an upper
splitting field. A unit gcd of the two individual real
resultants is a fast sufficient test for index one;
when it fails, the lattice index, not the resultant gcd,
is the exact certificate.

## What is removed, and what remains

At a tame prime and an inverse pair of degree \(g\)
with depths \(a,b\), the common part removes exactly
\(2g\min(a,b)\) from the rational norm valuation.
The residual contribution is \(g|a-b|\), on the
dominant ideal only. An inverse-fixed unramified orbit
has even residue degree and is removed completely.
At the degree prime there are no contributions.
In particular **\(C\) is supported solely at primes of
odd parent residue degree**. One may also use the odd
part if not in strict Q3; in strict Q3 the normalized
dyadic harmonic weight is a unit, so no dyadic ideal
needs to be removed.

Each \(\mathfrak c_d\) is coprime to its inverse, but this
does not assert rational coprimality across the two
conductors or even across distinct inverse pairs in one
conductor. In particular, when each layer has odd rational
valuation, the common subtraction is even, and each
residual layer still contributes odd valuation at that
prime. It may still cancel in the product. This is
exactly the remaining pointwise problem, now without
the common inverse depths.

## All odd conductors, including ramified nonunits

The real common-factor removal is not restricted to
prime-square degrees. At any odd conductor \(d>1\) that
is not a prime power, \(N(1-z^2)=\Phi_d(1)=1\), so
\(z-z^{-1}\) is a global unit. The entire inverse common
ideal descends and has square norm, with no leading-unit
assumption at any prime.

For a prime-power conductor \(d=p^j\), the same ideal
identity holds away from \(p\). At the unique ramified
prime of \(K_d\), let \(v\) be its normalized valuation,
and \(v^+\) the real-field valuation (so real elements
have \(v=2v^+\)). Set \(S=2U+tV\).
The decomposition \(2A=S+(z-z^{-1})V\) has one term
of even valuation and the other of odd valuation:
\(z-z^{-1}\) is a uniformizer and 2 is a unit. Thus
\[
 v(A)=\min(2v^+(S),1+2v^+(V)),\qquad
 v^+((U,V))=\min(v^+(S),v^+(V)).
\]
Zero terms have infinite valuation. This proves that
the real ideal removes exactly \(2\lfloor v(A)/2\rfloor\)
and leaves one ramified prime precisely when
\(v^+(V)<v^+(S)\). In general, therefore,
\(\mathfrak g_d=\mathfrak b_d\mathcal O_{K_d}
\mathfrak P^{\epsilon}\), where \(\epsilon\in\{0,1\}\)
and \(\mathfrak P\) is the unique prime over \(p\).
The exact inverse-primitive quotient is now
\((A)/\mathfrak b_d\mathcal O_{K_d}\): no common inverse
prime survives away from \(p\), and at \(p\) at most a
single factor survives. The scalar cofactor still
removes an exact square norm, **at every odd conductor**.
Consequently this squareclass-preserving primitive norm
decomposition applies to all odd-square degrees, not
just prime squares. The subsequent single-parent-degree
Hasse formula is still scoped to prime squares.

A sufficient condition for the ramified correction
\(\epsilon=0\) is \(H_b(1)\ne0\pmod p\), where
\(a=\lfloor\log_p n\rfloor\), \(b=\lfloor n/p^a\rfloor\).
Only terms indexed by multiples of \(p^a\) survive in
the cleared coefficients modulo \(p\), and the ramified
root reduces to 1. In particular the original prime-square
case has \(b=1\).
The derivative-preserving degree-25 shift \(c=62899\)
has upper complex inverse gcd index \(5^{25}\) and
real index \(5^{12}\), so the residual ramified factor
is genuinely needed. The shift is not a counterexample
to the original polynomial; it rules out omitting the
correction in this broader identity.

### More than inversion: all involutions at tame primes

For a mixed conductor, even residue degree does **not**
necessarily put inversion in the decomposition group.
For example at \(d=15,p=11\), the degree is 2 but
the Frobenius involution is 11, not \(-1\bmod15\).
Nevertheless **all even-residue-degree tame support
can be removed squareclass-preservingly**.

In a fixed odd cyclotomic conductor let
\(H=\mathrm{Gal}(K_d/\mathbf Q)[2]\), the subgroup of
elements of order dividing two. Starting with the
integral harmonic ideal, process all nonidentity
\(\sigma\in H\) in any fixed order. At each step, remove
\(\gcd(I,\sigma I)\) only away from primes ramifying in
\(K_d\), and continue with the residual integral ideal.
Each removed tame norm is square: nonfixed prime pairs
remove the same minimum depth on both sides; a fixed
prime has \(\sigma\) in its unramified cyclic
decomposition group, so its residue degree is even.
Equivalently the stable tame gcd ideal descends to
the index-two fixed field. Ramified factors can be
left unchanged in these additional steps.

After processing \(\sigma\), the residual ideal is
tame-coprime to its \(\sigma\)-translate and subsequent
divisions cannot restore a common prime. At an even
residue degree the corresponding cyclic decomposition
group has a nontrivial involution; its step deletes
that whole tame support. At odd residue degree the
action of \(H\) is free, and distinct primes in one
\(H\)-orbit are related by an involution. The residual
ideal thus has at most one prime in each such orbit.
The residual ideal may depend on the order of peeling,
but its rational norm squareclass does not. This is
valid for every odd-square degree; it still allows
overlap between different orbits or different
conductors, and does not imply a private odd witness.

For the fixed field \(F=K_d^H\), the surviving tame
primes split completely in \(K_d/F\), since their
odd-order decomposition subgroup meets \(H\) trivially.
The sparse property makes norm to \(F\) parity-faithful
for the surviving **ideals**: each prime of \(F\)
receives at most one residual valuation, with relative
residue degree one. Thus one can take a factor-\(|H|\)
field degree reduction without creating another tame
cancellation there. Projection from \(F\) down to
\(\mathbf Q\) can still add different prime valuations.

There are 900 exact decomposition-coset controls over
nine conductors, with 730 even-degree deletions and
170 odd-degree sparsity checks. These are valuation
models, not searches for harmonic counterexamples.
At \((d,p)=(15,11)\), a single prime ideal persists
under inversion-only peeling and disappears under
the actual Frobenius involution, demonstrating the
different scope of the two reductions.

## An unconditional global angular formula

Write \(T_o=T/2^{v_2(T)}\) and let
\(\sigma_q(T_o)\in\{1,-1\}\) be its residue modulo \(q\).
This is a sign: odd-parent primes contribute powers of
\(p^{f_p}\equiv1\pmod q\) to \(T_o\), while at an
even-parent prime \(v_p(T)=\nu_p/2\) and
\(p^{f_p/2}\equiv-1\pmod q\).
Define the primitive angular product
\[
 \Theta=\prod_{d=q,q^2}\prod_{\mathfrak p\mid\mathfrak c_d,\ p\ {\rm odd}}
    \chi_{k_{\mathfrak p}}(1-z_d)^{v_{\mathfrak p}(\mathfrak c_d)}.
\]
For the two full trace forms of the parent Newton
reduction,
\[
 \boxed{\displaystyle
  \prod_{p\ {\rm odd},\,p\ne q}\rho_p
   =\sigma_q(T_o)\,\chi_4(T_o)\,\Theta .}
\]
There is **no global or local square assumption**.

At an odd-parent prime choose the dominant side of each
inverse pair. Its two twist factors multiply to the
dominant angular marker raised to the absolute gap,
times \(\chi_p(-1)^{\min(a,b)}\). Since the degrees are
odd, the latter product across the pairs is exactly
\(\chi_4(p)^{v_p(T)}\). At an even-parent prime,
\(\mathfrak c_d\) is a unit and the ratio is
\((-1)^{\nu_p/f_p}\chi_4(p)^{\nu_p/2}\) by the
even-parent formula. These factors give the two scalar
characters of \(T_o\) on combining all primes. This is
the inverse-ideal version of the weighted half-gap
formula under the square hypothesis, but does not
require knowing or even assuming a square root of \(W\).
It removes the even gaps into an explicitly computable
real norm; only odd primitive gaps contribute to
\(\Theta\).

## Exact replay

Run `python3 Yamamura/Research/check_inverse_primitive_ideal.py`
(Python 3.12.16, SymPy 1.14.0, python-flint 0.9.0) and
the existing parent Newton checker.
On actual \(q=3,5,7\) both conjugate-gcd indices are 1
by full complex HNF and the real method; the latter
also finds indices 1 at \(q=11,13\) without requiring
the larger complex HNF. Five constant-shift controls
are not applications to the target. One tame nonunit
control has \(q=5,c=150,p=151\): the upper complex
index is \(22801=151^2\), the real index is 151, and
the local primitive and common depths agree with
direct lifted trace computations. For \(c=62899\)
the degree prime is a nonunit; both the exact odd-tame
formula and the ramified correction are checked.
The arbitrary-depth and actual parent trace replays
also check the unconditional local factorization of
the two scalar characters and primitive angular marker.

The initial full complex HNF at \(q=11\) was interrupted
rather than counted as a completed check. The real
certificate above is independent of that run. The
checker also directly compares real and complex indices
on the mixed actual packets \((n,d)=(225,15),(441,21)\).
At \((441,147)\) the complex HNF reached a 60-second
trial limit; the real method completed with index 1.
The unfinished complex run is not counted as a check.
