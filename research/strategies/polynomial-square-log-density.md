# Logarithmic density for arbitrary polynomial square-root families

Refs #1, #2, #36, #43. Role: mathematical research, target node, exploration.
Candidate mathematical proof; no Lean verification or universal coverage claim.

## Exact claim

Fix a nonconstant Q in Z[T], of degree d>=1, a positive integer c=1 mod 4,
and a progression t=a mod M (M>=1) on which Q(t) is odd. Put n(t)=c Q(t)^2.
The finitely many small t or n<=1 can be ignored. For each fixed K>=1, the
set of positive t in that progression for which fewer than K of the
second-band nonresidue witnesses below exist has relative logarithmic density zero:

    lim_{T->infty} (sum_{t<=T, t=a mod M, bad} 1/t)
                  /(sum_{t<=T, t=a mod M} 1/t) = 0.

Consequently the set with square discriminant has relative logarithmic density
zero. Under the published alternating-group containment, this gives the full
symmetric Galois group for logarithmically almost every parameter.
If gcd(a,M)=1, the same statement holds restricted to prime parameters t,
with weight log(t)/t in both sums. This is an extension of #36 (monomials);
ordinary logarithmic density over all square roots does not imply it on
sparse polynomial images, e.g. Q(t)=2t^2+1 or Q(t)=2t^3+2t+1.

## 1. Local identity including ramification

Let p>3 prime, p not dividing c, and suppose 2q<=n<3q with q=p^e, e>=1.
Set G_n=1+X+...+X^(n-1), A=q F_n, and n=p^b m, p not dividing m.
The coefficients of A are p-integral; reduction gives A=(X+X^2/2)^q in F_p[X].
Also G_n=(X-1)^(p^b-1) G_m^(p^b). This geometric Frobenius factorization and the corresponding generic resultant compression are kernel-checked in `Yamamura.Research.FrobeniusResultantCompression`; coefficient reduction of A is not. The monic resultant therefore satisfies

    R=Res(G_n,A) = 2^(-(m-1)) (1-(-2)^m)/3 mod p.

Indeed the contribution of H(1)=3/2, H=X+X^2/2, has exponent
(p^b-1)q divisible by p-1; the other power p^(b+e) acts trivially in F_p.
Evaluation of Res(G_m,H) at 0,-2 gives the displayed expression, as m is odd.
For n=1 mod 4 the rational discriminant is n q^(-(n-1))R (exact equality over Q;
Cullinan–Gajek-Leonard, INTEGERS 25 (2025) A39, pp. 2–3).
For n=cQ(t)^2, b is even, m=c(Q(t)/p^(b/2))^2. Hence when R mod p is nonzero,
the valuation b-e(n-1) is even and the unit character is

    chi_p(c (1-(-2)^m)/3).

A negative character proves nonsquareness. Zero is deliberately not treated
as a witness. If ord_p(-2)=r, then p=1 mod r and m=n mod r even when p divides Q(t).

## 2. An algebraic-curve complement lemma

Let f(X,Y)=Q(X)^2+Q(Y)^2. Choose any absolutely irreducible factor over
Qbar of f. Its coefficients belong to a finite number field; take a finite
Galois extension L/Q containing them and i. No component is vertical or
horizontal: for fixed X, f as a polynomial in Y has constant nonzero
leading coefficient (and conversely). Normalize and clear denominators.
For all but finitely many primes r splitting completely in L, this factor
reduces to an absolutely irreducible factor of f over F_r with its degree
preserved (Bertini-Noether good reduction). By Lang-Weil its affine curve has
r+O_Q(sqrt(r)) points (the fixed factor is understood in the constant).

Remove points where Q(x)Q(y)=0; at most d^2 such points since f=0 forces
both to vanish. Optionally also remove x=0 or y=0, costing at most 4d.
Let E_r be the number of ordered pairs (x,y) in the WHOLE zero locus of f
after these removals. For sufficiently large such r, E_r>=r/2. Each x has
at most 2d neighbors, since the leading coefficient remains nonzero.
The whole pair relation is symmetric; no symmetry of the selected
irreducible component is required. Chebotarev gives positive density of
these r, so sum_r 1/r diverges. Because i is in L, r=1 mod 4.

For every such prime r>=5, r not dividing cM, choose a prime p_r=3 mod 4
dividing (2^r+1)/3. This integer is 3 mod 4, and is not divisible by 3
because v_3(2^r+1)=1 by LTE. Thus p_r>3, ord_{p_r}(-2)=r, p_r=1 mod r,
and log p_r < r log 2. Distinct r yield distinct p_r. Discard finitely many
with p_r dividing c. Define

    S_r(x)=chi_{p_r}( c(1-(-2)^(c Q(x)^2))/3 ),

where the exponent is reduced mod r; Q(x)^2 here means its F_r value.
For every retained ordered edge (x,y), the two exponents are opposite
nonzero mod r. If z=(-2)^(cQ(x)^2), z has odd order, so chi(z)=1, and
1-z^(-1)=-z^(-1)(1-z). As p_r=3 mod 4,

    S_r(y)=-S_r(x), both nonzero.

Exactly half the ordered edges have negative first endpoint. Since each
vertex has <=2d neighbors, the number of negative classes is >=E_r/(4d)
>=r/(8d). This lower bound holds with or without the optional removal of
zero x/y, so also among units. For r not dividing M the CRT makes these
classes accessible in the given progression. This is the new ingredient:
we do not assume Q is a monomial, or that its value distribution is uniform.

Explicit example Q=2T^2+1: for any r=1 mod 4 and i^2=-1, the conic
2y^2+1=i(2x^2+1) has exactly r-chi_r(i) points. This follows from the
quadratic character sum for x^2-b, b!=0, or the split/nonsplit norm form.
After at most four zero-value removals, the same edge bound applies;
in this example no number-field splitting beyond r=1 mod 4 is needed.

## 3. Weighted moments along the polynomial sequence

Let C_r be the negative residue set and I_r(t) its indicator times the
indicator that 2p_r^e<=n(t)<3p_r^e for some e>=1. Put v=log t.
Since log n(t)=2d v+log(c LC(Q)^2)+O_Q(1/t), this band differs from the
periodic interval for phase (2d v+log(c LC(Q)^2))/log p_r only in a
neighborhood of its endpoints tending to zero as t->infty. Its length is
lambda_r=log(3/2)/log p_r. For two distinct r the frequencies
2d/log p_r, 2d/log p_s are rationally independent (otherwise distinct
primes have equal nonzero integer powers). Integrating Fourier modes over
v in [0,L] gives limiting band averages lambda_r and lambda_r lambda_s.
The o(1) phase error is harmless: sandwich by fixed endpoint
neighborhoods of width epsilon and then let epsilon decrease to zero.

For ordinary progression weights, the mean of each periodic residue
indicator is |C_r|/(Mr); for a pair it is |C_r||C_s|/(Mrs), by CRT.
For a periodic indicator of modulus D and mean rho, partial summation gives
sum_{A<=t<B} f(t)/t = rho log(B/A)+O(D/A), uniformly B>=A>=1.
The band intersections for the exact polynomial n(t) are unions of
intervals for all sufficiently large t, since n(t) is then strictly
increasing. Left endpoints are drawn from the geometric bands of the
two individual primes: their sizes are asymptotic to a constant times
p_r^(e/(2d)), so the reciprocal endpoints have finite sum. The accumulated
error is bounded for fixed r,s. Dividing by (log T)/M+O(1) proves

    E_log I_r -> alpha_r = (|C_r|/r) lambda_r,
    E_log I_r I_s -> alpha_r alpha_s.

For prime parameters in a reduced progression, use C_r intersect F_r^*.
The prime number theorem in each fixed reduced residue class modulo D,
and partial summation with log(t)/t, give on [A,B], B/A bounded,

    sum_{A<=t<B, t prime, t=b mod D} log(t)/t
       = log(B/A)/phi(D) + o_D(1), uniformly as A->infty.

The finitely many excluded primes dividing D contribute O(1). Band
intersections have O(log T) intervals, bounded B/A, and their endpoints
tend to infinity. The sum of the o(1) errors is o(log T) by Cesaro.
The denominator is log T/phi(M)+o(log T). Thus the identical moment
formulas hold with beta_r=|C_r intersect F_r^*|/(r-1) in place of |C_r|/r.
In either case beta_r>=1/(8d) for the retained large r.

For a finite set J put W=sum I_r and mu=sum alpha_r. The first moment tends
to mu and the variance to sum alpha_r(1-alpha_r)<=mu. For mu>K the limiting
upper probability W<K is <=mu/(mu-K)^2 by Chebyshev. Moreover

    alpha_r >= log(3/2)/(8d r log 2).

The reciprocal sum of the splitting primes diverges, hence mu grows without
bound along finite J. Taking the finite-J bound first and then exhausting
the splitting primes proves the claim, including arbitrarily many witnesses.

## 4. Limits and next obligations

This is not pointwise coverage. A zero-density set can still contain a
counterexample, or infinitely many of them, and no interchange of the
finite-prime-set and parameter limits has been made. It does not improve
#36's bound for all square roots; rather it handles sparse nonlinear
subsequences and prime parameters independently. Finite-prime obstructions
#8/#9/#23 remain. An actual universal solution still needs a pointwise
argument (e.g. adaptive prime selection or a global non-square norm proof).
A possible next attack is to combine this curve complement with a
degree-dependent prime search, but the band and prime-order constraints
would need simultaneous control for each t; this is open.

External standard inputs: Bertini-Noether good reduction and Lang-Weil
(see https://www.math.uci.edu/~mfried/paplist-cov/inv_gal.pdf and
https://msp.org/ant/2015/9-10/ant-v9-n10-s.pdf, Lemma 3.4);
Chebotarev splitting density (e.g. Neukirch, Algebraic Number Theory,
VII.13); PNT in fixed arithmetic progressions. No GRH assumed.
Formalization first needs the exact normalized resultant identity (shared
with #2/#36); next the finite-field complement/degree bound, then the
geometric and analytic inputs. No formal theorem or graph link claimed.

## 5. Verification and handoff

Replay: python3 Yamamura/Research/polynomial_square_density.py.
Local Python 3.13.5 / SymPy 1.14.0: 186 residue tables, 17918 ordered
complementary edges, 31 exact conic counts; 39 independent full-degree
modular Euclidean resultants (13 negative, 9 singular, 2 ramified).
Wall time 1.82 s, peak RSS 128644 KB. Tests cover r<100, r=1 mod 4, listed
polynomials and c=1,5,13, and degrees n<=2500 at listed primes. They do not
prove the Chebotarev/Lang-Weil or weighted-moment inputs.

Lean/lake/elan absent; git ls-remote fails DNS. Lean v4.36.0, standard cache,
unit tests, and verifier NOT RUN. On Lean-enabled checkout run
lake exe cache get; python3 -m unittest discover -s tests;
python3 scripts/verify.py. The Frobenius resultant compression input is now formalized. First remaining formal goal: coefficient reduction/instantiation of the local resultant identity above (including p|n) in ZMod p.
Target, Result, graph, and route unchanged.
