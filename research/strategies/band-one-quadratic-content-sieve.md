# A first-band sieve for primitive quadratic content

Refs #1 (scope comment 7563560837), #474 and #476. Mathematical
research, exploration. This is a necessary condition on an actual
harmonic norm, not an exclusion of every remaining square case.

Let n=q^(2h) be an odd prime-power square, L=lcm(1,...,n), and E
the unique quadratic subfield of Q(zeta_q), of discriminant
Delta=(-1)^((q-1)/2)q. Keep the exact projection

    T = product_{j=1..2h} N_{Q(zeta_(q^j))/E}(L F_n(zeta_(q^j))).

Let g be the positive rational content of T in O_E, and let D be
the positive squarefree kernel of g (primes with odd valuation).
If N(T) is square, the primitive part is epsilon times a square
in O_E by #474/#476, with epsilon=+1 in the real case, and
epsilon in {+1,-1} in the imaginary case (for q=3 the odd-order
roots of unity are already squares). The discriminant has the
same squareclass as N(T).

## Exact first-band character sieve

For any odd p != q with p^e <= n < 2p^e and e=floor(log_p n),
p^e F_n reduces to X^(p^e); that denominator is attained at one
term only. Therefore in each relative norm the reduction is the
appropriate power of the nonzero rational scalar L/p^e times a
root of unity of odd order dividing q^j. The product over j is
the scalar (L/p^e)^((n-1)/2) times an odd-order root of unity in
the residue ring. The exponent (n-1)/2 is even. At both places
of a split p these units are therefore squares. No choice of
which primitive root gives a particular place is needed. Also
p cannot divide g because T is a unit at both places. Consequently
a square discriminant implies the *same* signed content class
satisfies

    Legendre(epsilon D, p) = +1

at every such p split in E, including the full interval n/2<p<n
and all higher first bands. This is an actual test on a moving
content character, not a discriminant squareclass at p: at these
primes the full discriminant is already a local square.

In the real #474 Q3 family q=17 mod 24 we must also have D=5 mod
8. In the imaginary #476 Q3 family, T=3 mod 4 and g is odd.
If T/g=epsilon U^2 then U reduces to 1 mod 2 (squaring is an
automorphism on the residue units, since 2 is unramified).
So U^2=1 mod 4 and epsilon D=3 mod 4. Also (q/D)=-1 by #476.
In both families q does not divide g: at q the maximal
denominator term is the monomial of degree n, reducing to a
unit at each root. In particular epsilon D is neither a rational
squareclass 1 nor Delta in these respective families.

## Conditional size bound

Assume Dirichlet GRH. For fixed nonnegative nonzero smooth w
compactly supported in (1/2,1), expand the weighted prime sum
for chi_Delta(p)=+1, chi_(epsilon D)(p)=-1. Its characteristic
function at unramified primes is (1+chi_Delta)(1-chi_(epsilon D))/4.
All three nontrivial characters are indeed nonprincipal by
the preceding squareclass check. The smoothed explicit formula
and the uniform local zero count give the sum as

    n/4 * integral w + O_w(sqrt(n) log(2qD)).

Specifically the Mellin transform decays faster than
(1+|t|)^(-2), and the number of zeros at heights [t,t+1]
is O(log(2 cond(chi)(2+|t|))); all real parts are 1/2
under GRH. Prime powers contribute O_w(sqrt(n)) by the ordinary
Chebyshev bound (or O(sqrt(n) log n), which suffices here).
Removing primes dividing 2qD costs O_w(log(2qD)). One can use
the primitive characters and remove these primes explicitly.
See [the smoothed explicit formula, §1](https://kokunoyumeto.github.io/open-math-courses-public/courses/additive-indecomposability-of-the-primes/the-prime-mean-and-a-supply-of-nonsparse-transforms.html).
Under the square hypothesis the sum is zero by the exact sieve.
Thus for these two Q3 families and all sufficiently large n,
the squarefree content must satisfy log D >= c sqrt(n) for
some absolute c>0 (q<=sqrt(n)). This does not bound the actual
D above, and is not an unconditional use of GRH nor a proof of
nonsquareness.

## Exact replay

`node Yamamura/Research/check_band_one_quadratic_content_sieve.js`.
For n = 6561, 1681, 12769, 54289 the finite sieve leaves no
admissible D <= 10^7, even when tested on the larger set with
non-squarefree D admitted. The checked row counts are 197, 61,
351, 1291 respectively, including 4, 2, 3, 8 higher first-band
powers. At n=49 the first surviving D is 33; this is a control
showing the sieve need not eliminate all small candidates. The
replay checks the maximal-denominator monomial against direct
coefficient valuations in 103 rows, and uses exact modular
quadratic residue tables. These are bounds on hypothetical
content, not evaluations of actual content or new degrees
Lean 4.36.0 compiles `Yamamura.Research.BandOneContentSieve` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.BandOneContentSieve` and `Yamamura.Target`; import/axiom audit clean).
The first formalization target is the split finite-field
character criterion from the monomial reduction. The next
mathematical task is to bound the actual squarefree kernel or
prove it cannot fit the full character pattern.

## Lean verification status

`Yamamura.Research.BandOneContentSieve` compiles under Lean 4.36 and is kernel-checked: odd-order elements are automatically squares `x^(2k+1)=1 ⇒ x=(x^(k+1))²`, the first-band split criterion `z·c^(2m)` is a square for odd-order `z`, and even-power square transfer back to the odd part. Registered as graph node `band-one-content-sieve-input`. Character sieve, GRH-smoothed prime counts, and quadratic subfield bridges remain unformalized.
