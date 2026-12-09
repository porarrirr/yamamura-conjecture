# A nonreal-zero screen for surviving nonsquare kernels

Status: mathematical proof candidate; no Lean or repository verification run.
Scope: #1, exploration, target node. Dependencies: the first-band local
squareclass lemma (#19) and small-kernel exclusion (#28/#34) for the last
corollary only. No selected route or graph edits.

## Statements

For X sufficiently large, consider positive squarefree d > 1 with
d = 1 mod 4, d <= 3X/2. Call d a survivor if (d/p) is never -1
for primes 4X/5 < p < 9X/10. There are absolute C and X0 such that
every survivor with X >= X0 has a nonreal zero rho of the primitive
quadratic Dirichlet L-function L(s, chi_d), with

    Re rho >= 1 - (log log X + C)/log X,
    0 < |Im rho| <= log X.

For every epsilon > 0 there are O_epsilon((log X)^(4+epsilon)) such
distinct d. In particular this improves the O_epsilon(X^epsilon)
kernel count in #34, in the narrower fixed prime band above. The
statement makes no GRH assumption; a real exceptional zero by itself
cannot account for survival.

If n = d t^2 is in [X, 3X/2], n = 1 mod 4, d > 1, and disc(F_n)
is square, d is a survivor. Combining the above with the effective
small-kernel exclusion d > n^delta of #28/#34 (for its fixed
unspecified positive delta), the number of nonsquare candidate
counterexample degrees in [X, 3X/2] is

    O_epsilon(X^((1-delta)/2) (log X)^(4+epsilon)).

Take delta < 1, reducing it if necessary. Summing geometric blocks
gives the same bound for nonsquare candidate counterexample degrees
up to X. This last bound is conditional only on the correctness of
the cited earlier unconditional small-kernel reduction, not on GRH.

## Local reduction

Every p in the narrower band satisfies n/2 < p < n for all
n in [X, 3X/2]. In Z_(p)[T], p F_n reduces to T^p.
With G_n = F_n', G_n monic of degree n-1 and G_n(0)=1,

    disc(F_n) = n p^(-(n-1)) Res(G_n,pF_n),

for n = 1 mod 4. The resultant reduces to 1 modulo p; Hensel gives
a square unit, and n-1 is even. Thus the discriminant has the
squareclass of n at p. Also p cannot divide n since n/2 < p < n.
The square-discriminant hypothesis implies (d/p)=+1 for all
such primes. Quadratic reciprocity identifies it with chi_d(p),
where chi_d is primitive, real, even, nonprincipal of conductor d.

## Smoothed explicit-formula argument

Fix a real nonnegative smooth nonzero w supported in (4/5,9/10).
Let W(s) = integral_0^infty w(u) u^(s-1) du, an entire function.
Normalize W(1)=1. On 0 <= Re s <= 1, repeated integration by
parts in log u gives |W(s)| <= C_A(1+|Im s|)^(-A) for each A.
Moreover W(beta)>0 for all real beta.

Let S = sum_{k>=1} Lambda(k) chi_d(k) w(k/X). For surviving d,
all support primes have chi_d(p)=+1 except the primes dividing d.
At most one such prime can divide d <= 3X/2 when X is large, since
the product of two support primes exceeds 3X/2. The weighted PNT
and the O(sqrt(X) log^2 X) prime-power error therefore yield
S = X + o(X), uniformly in d.

Mellin inversion and contour shifting give the standard smoothed
explicit formula

    S = -sum_rho X^rho W(rho) + E,
    E = O_w(1 + X^(-1/2) log(2d)),

over nontrivial zeros counted with multiplicity. For clarity,
start with -L'/L on Re s=2, shift to Re s=-1/2, use the
functional equation and the absolutely convergent logarithmic
derivative at Re(1-s)=3/2 to bound the remaining line, and
include the trivial zero at 0 in E. Horizontal contours can
be chosen avoiding zeros using standard local zero counts;
the rapid Mellin decay makes their integrals vanish. The
nonprincipal character has no pole at 1. All sums here are
absolutely convergent by Mellin decay and the zero count below.

The standard uniform Dirichlet zero count, with multiplicities,
gives N(0,T,chi_d) << (T+1) log(2d(T+2)) for nontrivial zeros.
Dyadic grouping gives, for A>1,

    sum_rho (1+|Im rho|)^(-A) <<_A log(2d),
    sum_{|Im rho|>T} (1+|Im rho|)^(-A)
      <<_A T^(1-A) log(2d(T+2))  (T>=2).

Every real zero contributes -X^beta W(beta) <= 0 to S.
Hence it can be dropped in an upper bound, irrespective of
its distance from 1. Take T=log X, A=4. The high nonreal
zeros have total absolute contribution O_w(X/(log X)^2).
If all nonreal zeros of height at most T have real part
less than sigma=1-(log log X+C)/log X, then their total
absolute contribution is at most

    C'_w X^sigma log(2d) <= 2 C'_w exp(-C) X.

Choose C large so this is less than X/4; the high-zero
bound and E are o(X). This contradicts S >= X/2 for large X.
Thus the stated nonreal zero exists. The argument does not
assume absence of real zeros or simplicity of nontrivial zeros.

## Log-free density and multiplicity of degrees

Use Jutila's log-free zero-density estimate in the range
sigma >= 4/5, in the form

    sum_{q<=Q} sum_{chi mod q primitive} N(sigma,T,chi)
       <<_eta (Q^2 T)^((2+eta)(1-sigma)).

Reference: M. Jutila, On Linnik's constant, Math. Scand. 41
(1977), 45–62; the precise form is stated in the proof of
Lemma 7.3 of Klurman et al., Multiplicative functions in short
arithmetic progressions, Proc. London Math. Soc. (2023),
https://doi.org/10.1112/plms.12546 .
The latter explicitly gives the exponent 2+eta in the
near-one range. This is a classical analytical input, not
a new density estimate.

Apply with Q=2X, T=log X and the sigma above (which is
>=4/5 eventually). The logarithm of the upper-bound power is

    (2+eta)(log log X+C)(2 log X + log log X + O(1))/log X
      = (4+2eta) log log X + O_eta,w(1).

Distinct d give distinct primitive characters. Since each
survivor contributes at least one zero, choosing eta=epsilon/2
proves the polylogarithmic bound. For the degree count, each
d > X^delta supports at most sqrt(3X/(2d)) integers t.
Multiply by the kernel bound. All endpoints and constants
are asymptotic, not explicit numerical cutoff certificates.

## Independent finite arithmetic check

The companion check is a finite test of the survivor predicate,
not a test of L-function zeros or the asymptotic theorem.
For X=2^k, 5<=k<=17, enumerate every squarefree d=1 mod 4,
5<=d<=floor(3X/2), sieve primes and use Euler's criterion.
Zero residues are not discarded: only a Legendre symbol -1
excludes a kernel. The survivor lists are
X=32: [5,13,17,21,29,33,37,41];
X=64: [13,17,29,37,53,57,69,77,89,93];
X=128: [61,105]; X=256: [53]; all nine tested powers from
512 through 131072: empty. These are discrete test blocks,
not continuous coverage of all X or proof of an asymptotic.

## Remaining obstacles and handoff

This sharpens the nonsquare-kernel screen, but does not remove
all possible exceptional kernels. In particular d=1 is the
principal character, with a pole at 1, and the proof cannot
be extended to square degrees by ignoring that pole. For
square degrees the band-2 exponential character has potentially
exponential conductor; substituting it here gives no useful
uniform near-one cutoff. A new witness or global arithmetic
obstruction remains necessary. #163 also obstructs simply
testing more fixed primes.

First mathematical obligation: prove a pointwise exclusion
of the necessary nonreal zero configuration, or show another
local band excludes all surviving kernels. Separately attack
the odd-square degrees surviving the dyadic hard quarter (#168).

Lean candidate module only formalizes the elementary sign
bookkeeping, not the analytical inputs or the target.
Formalization obligations: local squareclass theorem and its
integration, weighted PNT, explicit formula with all
convergence bounds, Jutila density estimate and counting.
Run from a Lean 4.36.0 checkout:

    lake exe cache get
    lake env lean Yamamura/Research/NonrealZeroScreen.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean, cache, repository tests and verifier not run (no Lean,
lake or repository checkout available in the execution container).
