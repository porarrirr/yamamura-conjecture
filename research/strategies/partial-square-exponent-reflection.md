# Partial square-exponent reflection with shared-order divisibility

Refs #1 (target/exploration), #151/#202 (band bridge), #179 (mixed Frobenius),
#211/#214/#216/#219 (global reflection). Primary role: mathematical research.
Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541778004.
No edits to Target, Result, graph or active route.

## Exact statement (proof candidate)

Let p be odd, 2<=m<p, and let P=m sum_{j=1}^m X^(j-1)/j over F_p.
Assume P(1)!=0. Factor P=prod f_i^h_i into monic irreducibles, with
degree r_i and order d_i of a root alpha_i in F_(p^r_i)^*. All
roots are nonzero. Let L=lcm_i d_i and partition factors into a minus
set I and a plus set J. Set A=lcm_{i in I} d_i, B=lcm_{i in J} d_i
(empty lcm=1). Write C(n)=Res(P,G_n), G_n=(X^n-1)/(X-1).

Let s be positive odd, p not dividing s, n=s^2. Assume d_i does not
divide n for every i. There exists a positive odd s' coprime to p
with n'=s'^2 congruent to -n mod A and n mod B if and only if:

* v_2(A)<=1;
* for each odd prime q, min(v_q(A),v_q(B))<=2v_q(s);
* for each q=3 mod 4, v_q(A)<=2v_q(s).

Then C(n') is also nonzero and its Legendre sign relative to C(n) is
(-1)^W if p=3 mod 4, where W=sum_{i in I, d_i odd} h_i*r_i.
For p=1 mod 4 the sign ratio is +1. In particular, an odd W yields
an exact sign-reversing pair even when m is an integer square.

### Proof

CRT compatibility is A,B gcd dividing 2n. On odd primes this is the
second displayed condition. Odd squares are 1 mod 4, giving the
first condition. If q=3 mod 4 and v_q(A)>2v_q(s), a square congruent
to -s^2 mod q^v_q(A) would, after dividing by q^(2v_q(s)), yield a
square root of -1 modulo q; impossible. Conversely, solve prime
power by prime power at the largest modulus. If the larger modulus
has plus sign take s'=s; if minus and the prime power divides s^2
take s'=s. Otherwise q=1 mod 4 and choose s'=u*s with u^2=-1
modulo that prime power (Hensel lifting). The smaller conflicting
modulus is killed by s^2. At 2 take s'=s, since the minus modulus
has exponent <=1. Combine by CRT, imposing oddness and s'=1 mod p
if necessary. The periods divide products of p^r-1 and are prime
to p. This proves necessity and sufficiency.

For a minus root alpha, G_n'(alpha) in this paragraph means G_{n'}(alpha),
not a derivative. It equals -alpha^(-n)G_n(alpha), directly by the
geometric identity; for plus roots it equals G_n(alpha).
Since d_i does not divide n, these values are nonzero. Taking norms
from F_(p^r_i) gives the ratio Norm(-alpha_i^(-n))^h_i for minus
factors. The quadratic character of a norm equals the quadratic
character in the extension (raise the norm to (p-1)/2).
For p=3 mod 4 and odd r_i the 2-part of p^r_i-1 is exactly 2.
An odd-order alpha is square while -1 is nonsquare, and an even-order
alpha (necessarily v_2(d_i)=1) is nonsquare while -1 is nonsquare.
Thus only odd-order odd-degree factors contribute a negative sign.
For even r_i or p=1 mod 4 the extension multiplicative group has
order divisible by 4; -1 and every alpha with order having 2-part
at most 2 are squares. Multiplicity gives the stated exponent W.

This removes the unnecessary gcd(A,B)<=2 restriction of fixed +/-1
assignments: shared odd prime powers may instead divide s^2. It also
does not require -1 to be a square modulo the whole root-order period.

### Band bridge

For a genuine degree n=s^2, p not dividing s, and m p^e<=n<(m+1)p^e,
m<p, e>=1, the p-integral polynomial p^e F_n reduces to
H_m(X)^(p^e), H_m=X P/m. With G_n monic of even degree n-1,
Res(p^e F_n,G_n) reduces to m^(-(n-1)p^e) C(n)^(p^e),
because Res(G_n,X)=1. The scalar is a square; the odd Frobenius
power preserves character. Padding is valid since G_n is monic.
For n=1 mod 4, disc(F_n)=n Res(F_n,G_n) (see #151). The factor
p^(e(n-1)) is a square and n is a p-unit square. Thus nonzero
negative character of C(n) proves rational discriminant nonsquare.
This is a prose proof candidate; #202 reports a formal general band
bridge on its own branch, not integrated here.

## Square leading band m=9, p=359

Exact monic factorization (over F_359), with exact root orders:
- X+158: 358=2*179.
- X^3-157X^2-141X-66: 23134139=7*37*179*499.
- X^4+45X^3+81X^2-151X-85: 1845590240=32*5*13*179*4957.

All are irreducible and P(1)!=0. Reflect the cubic alone (W=3).
Let D=625247=7*179*499. For s=D*t with t odd and 37,p not
dividing t, the shared prime 179 and the bad primes 7,499
are killed by s^2. The cubic retains order factor 37, so it is
nonsingular; the other factors have even order and cannot divide
odd n. Let L=238525928207840 and M=L/gcd(L,D^2)=381490720.
Let k=41242241, so k^2=-1 mod 37 and k=1 mod M/37.
Then D^2*k^2 agrees with -D^2 modulo the cubic order and +D^2
modulo both other orders. It follows for every odd t not divisible
by 37 that C(D^2 t^2) and C(D^2 (kt)^2) have opposite signs.
The map t->kt mod M is a bijection, preserving parity and the
37 restriction. Exactly half the indicated residues mod M have
negative sign; p-coprimality is independent by CRT. (The sign
identity itself does not require p-coprimality; the stated
discriminant bridge does.)

This is unavailable from global reflection since m=9 is square
and the quartic order is divisible by 32. It is also unavailable
from literal independent +/-1 shifts: the cubic order shares
179 with the other factors and includes 7,499 (both 3 mod 4).

Concrete exact hard-third-quarter certificate:
e=7, t=4207, s=2630414129, n=6919078490042828641,
C(n)=35 mod 359, quadratic nonresidue. This n satisfies
9*359^7<=n<10*359^7 and 3Q/2<=n<7Q/4 for Q=2^floor(log2 n).
Two actual degrees in the SAME band and hard quarter at e=11:
t=551358229, t'=561668789,
n=118842274422562640758960798969,
n'=123328604195840298776132069689.
C(n)=18, C(n')=341 modulo 359; their signs are opposite.
Here t'=kt mod M. The first is a square residue and the second
a nonresidue (18 is twice 9 and (2/359)=1).
These are not claims of new disjoint coverage from every other method.

Infinitely many e have a nonempty fixed-relative-width intersection
of band nine and the hard dyadic quarter: the e=7 interior provides
an anchor and multiples of log_2(359) recur arbitrarily close
modulo 1 (irrational since 359 is not a power of two). Root intervals
then grow without bound. Each contains asymptotically half negative
residues among odd t with 37,p not dividing t, by the fixed CRT
period M*p. This gives infinitely many square-leading-band witnesses,
not a global density or pointwise result.

## Verification and next steps

Exact local Python 3.13.5/SymPy 1.14.0 replay PASS, 8.37 seconds,
131036 KiB peak RSS: factorization/irreducibility and exact root
orders, 97 paired full quotient multiplication determinants, three
hard-quarter witnesses, and one same-interval pair. The determinant
is computed without the factorization, using binary geometric sums
in F_p[X]/P. Exploratory search found no square-band m=4 instance
in the examined bounded-degree-factor search up to p<5000; this is
not a certified exhaustive negative result. Do not infer a general
obstruction from it.

Lean/lake/elan absent on PATH. Git clone/ls-remote failed:
fatal: unable to access ... Could not resolve host: github.com.
Fresh checkout, cache, Lean, repository tests and verifier NOT RUN.
No formal declarations or links claimed. The Lean candidate only
contains the rootwise field identity and elementary numerical
congruences; first unresolved goal is the CRT equivalence and norm
character calculation with factors, then connect to #202.
Replay: python3 Yamamura/Research/check_mixed_band_reflection.py
Next: lake exe cache get; lake env lean Yamamura/Research/MixedBandReflection.lean;
python3 -m unittest discover -s tests; python3 scripts/verify.py.

Remaining pointwise obligation: for every prescribed odd square,
select a prime/exponent and a nonresidue (or odd valuation).
The reflection pairs two degrees; it does not force the given degree
to be the negative member. The next mathematical step is to investigate
a degree-dependent prime selection and compatible multiple reflection
components; fixed finitely many primes alone cannot close the target.
