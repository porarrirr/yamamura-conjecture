# Transport full harmonic local squareclasses by finite prefixes

Refs #1 (scope comment 7569064259), #387/#487/#488/#489/#496.
Mathematical research; exact unshifted harmonic input. This is
not a selector for all third-quarter odd squares.

## Transport theorem

Fix an odd p and J>=2. For an odd square n prime to p let
e=floor(log_p n)>=J, P=p^(e-J+1), M=floor(n/P), and
m=floor(M/p^(J-1)). Let G_n=1+...+X^(n-1). Write
H_m=sum_(j=1..m) X^j/j, K=m H_m/X monic over F_p.
Assume m>=2 (m=1 is already a unit square for every odd square).
Put L=ord(X in (F_p[X]/((X-1)K²))^*), and T=lcm(L,p-1).

For any two such n with the same M and the same n mod T,
their entire actual p-adic squareclasses coincide if
all stationary values in the common singular residue
orbits have normalized depth <J. The same conclusion
holds for the exact valuation and unit residue of the
normalized resultant, before restoring square factors
of the rational discriminant.

### Singular part: use the actual top denominator digits

At an exact nonidentity n-th root xi put z=xi^P.
Powering by P permutes the stationary roots (p does not
divide n). In their unramified ring of integers,

    p^e F_n(xi) = U_M(z) modulo p^J,
    U_M(Z)= sum_(j=1..M) (p^(J-1)/j) Z^j.

The only terms that survive have denominators k=jP,
and the constant term p^e vanishes. Coefficients
p^(J-1)/j are integral since M<p^J. Mod p the result is
H_m(z)^(p^(J-1)). Let S=gcd(G_n mod p,K); the simple
factor G_n modulo p is separable here. S encodes all the
singular stationary residues. Their exact lifts as z are
the Teichmuller roots of those residues, independent of n
when S is fixed. Thus each orbit's degree, actual depth
below J, and first unit residue norm are determined by M
and S (a depth >=J is unresolved, not assumed away).

### Complement: keep the quotient, not only its gcd

Because L is the geometric-sum period modulo K², G_n mod K²
is fixed by n mod L. This makes S fixed and determines
(G_n/S) mod K, by exact division modulo K² before reducing
modulo K. The complement equals Res(G_n/S,H_m) mod p:
the Frobenius power on H_m leaves this F_p resultant fixed.
The X factor gives (-1)^deg(S)/S(0), the coefficient factor
gives m^(-(n-1-deg(S))), and the K factor comes from
Res(K,(G_n/S) mod K) with the usual reversal sign.
All are determined by n mod T, since n is odd and the
coefficient exponent is determined modulo p-1.

This proves both valuation and exact unit transport for the
normalized resultant. Restoring the discriminant multiplies
by the square n (and an even power of p), with sign +1 for
odd square n, so it leaves the local squareclass unchanged.
The modulo K² condition is what controls the complement
when a singular factor of K has been removed.

For any initial Q3 odd square n0 prime to p in the interior
of its M interval, impose s congruent to sqrt(n0) modulo T.
The scaled M intervals at higher e contain a strictly Q3
subinterval infinitely often, by the irrational rotation
of e log_2(p) (p is odd). The corresponding square-root
interval lengths grow unboundedly. Hence a successful
finite-depth template certifies infinitely many actual
Q3 squares with the same two p-adic bits. Similarly, in any
fixed exponential tower with an invertible base modulo T,
restrict the exponent to its period and use homogeneous
torus recurrence to retain both the Q3 and M interiors.

## Exact templates and replay

`node Yamamura/Research/check_finite_digit_transport.js`
computes both normalized bits and independently compares
all actual harmonic coefficients at the active roots for
n=115² and n=1281². For all four templates it constructs
and checks a further strict Q3 square with the same depth,
unit and residue-orbit data from a higher e.

| template n0 | p | J | M | T | depth | unit mod p |
|---|---:|---:|---:|---:|---:|---:|
|115²|11|3|1202|9743580|3|9|
|1281²|13|2|57|28548|3|9|
|9*49^92|883|2|1829|778806|1|399|
|127^18|11|2|26|110|0|2|

The first three depth examples are the actual controls of
#487, #488 and #496, now retaining the complete unit in the
same transport. The last row certifies the original
conductor-127 tower at two exponents h=9,3279 and in infinitely
many corresponding Q3 cells at p=11. At h=9 it can also
be checked from the band-2 symbol chi(3(2^n+1)), giving -1.
This does not settle all exponents of that tower or eliminate
paired support at other primes. No priority claim on tracing
a finite degree already covered by another method.
Lean 4.36.0 compiles `Yamamura.Research.FiniteDigitTransport` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.FiniteDigitTransport` and `Yamamura.Target`; import/axiom audit clean).
First formalization: coefficient prefix congruence and the
quotient-mod-K lemma. Remaining: enforce a useful prefix
and residue at some prime for each prescribed hard degree.

## Lean verification status

`Yamamura.Research.FiniteDigitTransport` compiles under Lean 4.36 and is kernel-checked: prefix transport `I^(k+1) ⊆ I^k` controlling all shallower digits, nonsingular quotient retention `s·a − s·b → s·(a−b)`, depth factor transport, and exact template dimensions — the stated first formal prefix/quotient goals. Registered as graph node `finite-digit-transport-input`. Pointwise prime selection and the geometric-sum period modulo `K²` remain unformalized.
