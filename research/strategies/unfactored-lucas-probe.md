# Unfactored Lucas probes and actual independent rank at 953²

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7647627042),
refs #689, #725, #731 and #734. Mathematical exploration on target,
with no change to the endpoint, selected route, graph or verifier.

**Actual rational witness at 953².** There is a rational prime
p>908209 with odd valuation of the *full* discriminant. This
witness is unlocated: the proof computes the character of the
full resultant modulo an unfactored 662-bit modulus and excludes
all eligible primes at or below the degree. It is not merely
another odd ideal or a necessary condition under squareness.

## Remove the prime-norm requirement

Let q>3 be an odd prime and E the real qth cyclotomic field.
Its ring of integers is Z[z+z^-1]. Use the real positive probe
t=3−z−z^-1. Its norm N is the Lucas number L_q: in the quadratic
ring of the golden ratio phi, set lambda=phi², so lambda+lambda^-1=3.
Factoring the product of 3−x−x^-1 over qth roots and pairing inverses
gives Norm(t)^2=L_q² (q is odd), and both sides have positive roots.

The quotient O_E/(t) is canonically Z/N: set z+z^-1=3 in its
monogenic integral presentation. In particular **no factorization of
N is needed** to get the combined auxiliary Hilbert word. Here even
the complex root coordinate can be provided globally. Put F=F_q for
the Fibonacci number, distinct in notation from the harmonic
polynomial. The Fibonacci–Lucas identity is N²−5 F²=−4. The integer
N is odd (q>3 prime, so not divisible by 3), whence F and 2 are units
mod N. Set

    sqrt5=2/F mod N, phi=(1+sqrt5)/2, R=phi² mod N.

Then R+R^-1=3 and R−1=phi is a unit. Moreover the **integral
identity** lambda^q−1=phi^q L_q proves R^q=1 even modulo prime
powers, not just on the radical of N. Thus every prime dividing N
splits fully at q (the reduced R has order q); the two inverse
coordinates give the same real place. There is exactly one real
place over each p dividing t because the quotient is Z/N, and its
depth in t is exactly v_p(N).

At an odd auxiliary prime p there are two cases. We require that
both harmonic inputs a,b (the norms of the two harmonic packet
values to E) be units at all of its places. Then the auxiliary
part of the (a,sigma^k t) Hilbert bit is the residue character
of a at label −k, raised to the depth of t; likewise for b.
Summing these Hilbert bits for **all** p|N is therefore exactly
the Jacobi-symbol bit of the corresponding integer coordinate
modulo N. This is true with repeated prime factors and does not
suppose N prime or squarefree. One gcd over N for all harmonic
coordinates proves the unit premise. If a rational F evaluation
is used instead of A=L F, all its denominators must be units
modulo N; the implementation certifies this from the split
residue class and exact divisibility checks. The L powers that
disappear in the real norms are squares.

The dyadic check from #734 is unchanged: t is a unit since an
odd prime-order root cannot reduce to an order-three root, and
the real harmonic norm jets vanish by inversion. The infinite
and degree-prime terms are trivial. At other odd primes the
probe is a unit, and the same proper odd-period differences and
even-inversion norm kill nonsplit entries. Every unknown
surviving p therefore splits fully at q and contributes exactly
one outer product to the two-probe harmonic matrix; see #734.
The norm/quotient argument works for any odd prime q>3, while
the two harmonic unit premises and the rank remain arithmetic
obligations at a prescribed q.

## Efficient exact relative upper row

In the cyclic ring (Z/N)[X]/(X^(q²)−1), form the orbit product of
the rational harmonic polynomial under X -> X^(1−q) (equivalently
the opposite wild generator). The product can be doubled by
automorphisms, so only 15 full cyclic products are required at
q=953. Reduction by Phi_(q²) may be delayed to the end. Indeed
outside the exponent residue 0 modulo q, every orbit consists
of all q exponents in that residue, with equal coefficients
in the product; subtracting the single Phi_(q²) row cancels
that entire orbit. The remaining coefficients at X^(qj), after
subtracting their last coefficient, give the relative norm
as a polynomial in Y=X^q. This procedure uses only exact
ring multiplication, so no modular division pivots are assumed
units. The original lower packet is a simple cyclic row sum.

Both rows can now be evaluated at all powers of R in Z/N and
multiplied at inverse pairs for the real values. Independent
binomial reductions X^q−R^k check the upper relative product
at k=1,q−1. This applies to the actual 662-bit modulus at q=953,
not just to a small field. The direct 113² control recovers the
two old auxiliary masks of #734, independently of its primality
certificate and ordinary resultants.

## Actual 953² rank

For q=953, N has 662 bits. The exact content gcds are both one:
none of its prime divisors meets either harmonic norm. The two
primitive auxiliary words (lower, upper) have weights 232 and
230 and are units modulo Phi_119^4. At the actual lower-only
anchor p=1907, the circular word is also a unit in this same
quotient, while the upper circular word is zero. The 39 eligible
fully split lower-field primes below degree leave only this anchor
and its two stationary roots of depth one (see #731; also replayed).
Thus the two probes give a triangular residual matrix with unit
diagonal. As in #734, at least **two** other rational primes
p>953², fully split at 953, have odd harmonic branch depth and
a nonzero joint probe contribution. At least one has **upper**
odd branch depth, so by the nonlifted row exclusion of #725
it is fully split at 953². It is at least 4·953²+1, since
2·953²+1 is composite. The lower and upper demands do not
necessarily select the same prime.

If there are exactly two additional joint contributors, their
relative depth determinants and their probe angular determinants
must both be units in the primitive quotient, by the factorization
in #734. In particular when each has one odd lower and one odd
upper real label, their relative upper labels cannot coincide
modulo 119. This is a conditional restriction on their actual
support, not a proof that only two contributors exist.

## Scalar part and verification

The two unfiltered rational norm characters at 953² are exactly
(W_lower/N)=−1 and (W_upper/N)=+1. These are Jacobi symbols,
**not** the two original Hasse products. The full cleared
resultant W is their product at the character level, so
(W/N)=−1. By multiplicativity of the Jacobi character as a
function of its numerator, some rational prime p with (p/N)=−1
has v_p(W) odd. All primes dividing N are coprime to W.
The square discriminant prefactor at this odd square degree
preserves that parity.
This scalar bit is the sum of the two unfiltered Jacobi profiles;
it does not follow from the two projected ranks. Its possible
below-degree contributors can be screened using the leading
harmonic reduction: if every stationary factor has even residue
degree, its valuation contribution to W is even regardless of
higher lifts. At 953² the exact check of all 19,003 eligible
negative-(p/N) primes below the degree leaves no odd residue-degree
stationary factor. This uses (p/N), not (N/p). The primes 2 and q
are both units in W, and when the leading band is 1 the stationary
gcd is empty. Therefore p>953². This proves a full nonsquare
by odd rational valuation at this particular degree; it also
settles the needed per-degree alternative regardless of whether
the witness is isolated or a nonsquare collision. It is not a
new proof for arbitrary q, nor does the character identify p.
The full-size replay with the independent binomial comparisons
reached both unit gcds in 186.12 s with peak 3,779,196 KiB RSS;
the additional prime screens then took only a small fraction of
the runtime.

Replay, Python 3.12 / FLINT 0.9 / SymPy 1.14:

    python3 Yamamura/Research/check_unfactored_lucas_probe.py --q 113
    python3 Yamamura/Research/check_unfactored_lucas_probe.py --q 953
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The Lean module checks the integral Lucas root identity and the
unit difference R−1; the cyclotomic field linkage, reciprocity
and numerical certificates are written arguments and exact
arithmetic. Next: control actual multi-site shared support
uniformly, not just build additional finite prime banks.
