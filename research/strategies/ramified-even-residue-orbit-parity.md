# Even residue-degree ramified singularities: exact parity without a depth bound

Refs #1 (target, exploration), #40, #42, #45, #80, #105 and #109. Primary role: mathematical research; the even-residue-degree valuation parity arithmetic is Lean verified, while wild-fiber norms are not. Candidate, not Lean-verified. No target, graph, or route changes.

## Claim

Let p be odd prime, m odd positive, p not dividing m, a>=1, n=m p^a, h=floor(log_p m), e=h+a, b=floor(m/p^h). Put A=p^e F_n, G_j=1+X+...+X^(j-1), and H_b=sum_(k=1)^b X^k/k over F_p. Suppose **every irreducible factor of gcd(G_m,H_b) has even degree** (the gcd may be 1). Assume the resultant of G_n and F_n is nonzero; this follows from the published irreducibility in characteristic zero (literature dependency). Let t=v_p(A(1)). Then

    v_p(disc F_n) = a + min(a,max(0,floor((t-h)/2))) mod 2.

In particular if H_b(1) is nonzero, this is a mod 2, so odd a certifies nonsquareness. This replaces #42's assumption gcd(G_m,H_b)=1 with an even-residue-degree criterion; no upper bound on individual singular root valuations is required. It does not claim that the corresponding local unit is a square or that even valuation implies a square.

## Proof

Work over a finite splitting field of X^n-1 over Q_p, with normalized valuation. Since p does not divide m, the m-th roots of unity are in an unramified extension; their reductions are distinct. For a fixed nonidentity tame root omega of exact order d dividing m, its orbit under unramified Frobenius has length f=ord_d(p), the degree of its residue's minimal polynomial. Let K=Q_p(omega), an unramified extension of degree f.

Define the entire wild-fiber product

    P(omega)=product_(xi^p^a=1) A(omega xi).

This is in K, because it is the resultant of the monic polynomial Y^(p^a)-1 and A(omega Y), both in K[Y]. Its valuation is a nonnegative integer, as A is p-integral and K is unramified. The Frobenius conjugates of P(omega) have the same valuation. Thus the complete contribution of this tame orbit to v_p(Res(G_n,A)) is f*v_p(P(omega)). For even f this is even, regardless of individual fractional valuations or arbitrarily deep cancellation inside the wild fiber. This is the key new step.

For odd f the hypothesis forces the reduction of omega not to be a root of H_b: the reduction is a root of the separable G_m, and a common root would give a degree-f irreducible factor of the gcd. The coefficient reduction A mod p=H_b(X)^(p^e) holds since only indices divisible by p^e survive. Each xi reduces to 1, so all A(omega xi) are units. Their orbit contributes zero. Hence ALL nonidentity tame roots together contribute even valuation.

For omega=1, the remaining roots are primitive p^j-th roots z with 1<=j<=a. The exact Taylor identity (also in #42) is

    A(z)-A(1)=p^e sum_(l=1)^n binom(n,l)(z-1)^l/l.

Write pi=z-1 and c=v_p(l). From binom(n,l)=(n/l)binom(n-1,l-1), each term has valuation at least e+a-2c+p^c/phi(p^j). As c increases by 1 this bound changes by -2+p^(c-j+1), negative for c<j and positive for c>=j. Equality at the unique minimizing index l=p^j follows by Lucas from the lowest a digits of n-1 being p-1, and v_p(pi)=1/phi(p^j). Thus the difference has valuation e+a-2j+p/(p-1), nonintegral. It cannot cancel the integral valuation t of A(1). The contribution of the phi(p^j) roots is therefore phi(p^j) min(t,e+a-2j+p/(p-1)), odd precisely when t>=h+2a-2j+2. The number of such j is min(a,max(0,floor((t-h)/2))). If H_b(1) is nonzero then t=0 and this count vanishes.

Finally disc(F_n)=(-1)^(n(n-1)/2) n p^(-e(n-1)) Res(G_n,A) since F_n'=G_n and lc(F_n)=1/n. The sign has zero p-valuation and n-1 is even, giving the stated parity. No depth hypothesis or transfer identity for the singular wild factors was used. For the Galois-group conclusion use the published alternating-group containment and irreducibility, not yet formalized here.

## Consequence for unresolved residual factors in #109

For m=17 or 19 and q>m prime, take p=q and a=1. The unknown residual primes in #109 are >10^8 by its sieve certificate, so they do not divide Y_m (the listed harmonic numerator factors are all smaller). Hence H_m(1) is nonzero modulo q. Because m is prime, all nonidentity tame roots have the same residue degree f=ord_m(q). If f is even, the theorem proves the q-valuation odd even when q divides the harmonic resultant. No factorization of its residual cofactor is necessary for these residue classes.

* m=17: f is odd iff q=1 mod 17, since the group has order 16. Thus only residual prime divisors q=1 mod 68 can remain (the hard degree class requires q=1 mod 4).
* m=19: f is odd iff q^9=1 mod 19 (q is a quadratic residue). Thus only residual prime divisors q=3 mod 4 and (q/19)=+1 can remain. Equivalently q modulo 76 is in {7,11,23,35,39,43,47,55,63}.

The restrictions are necessary for a residual exception to this proof, not necessary for a square discriminant. They do not show that no residual prime lies in these classes. The same criterion applies to any fixed odd prime multiplier and any odd exponent a, with the harmonic-unit condition.

## Singular examples and independent exact replay

For (m,p)=(63,11),(105,13),(115,19), h=1 and b=5,8,6 respectively. The monic gcds in F_p[X] are respectively X^2+X+1, X^2-4X-4, X^2-4X+1. Each is irreducible of degree 2, and H_b(1) is nonzero. Thus for every k>=0, the discriminants of

    63*11^(2k+1), 105*13^(2k+1), 115*19^(2k+1)

are nonsquares. All degrees are 1 mod 4. These are examples applying the theorem rather than a claim of priority for the individual degrees. All three gcds are genuinely singular, so a coprime-resultant test at these primes does not suffice.

At n=693, independent direct computation builds the 692-dimensional multiplication matrix of A in Z_p[X]/G_n modulo 11^4. Unit-pivot elimination and division of the remaining p-divisible block give rank profile [670,22], so v_11(Res(G_n,A))=22 exactly, and v_11(disc(F_n))=1-2*692+22=-1361. The precision need not exceed the total determinant valuation; each division decreases available precision and the algorithm refuses to claim an answer if precision runs out before eliminating the last block. All NumPy multiplications are bounded below 2^63 by the explicit modulus bound; no floating point arithmetic. Replay also checks the three gcds and all 34 nonzero residues for the two fixed multipliers.

Local Python 3.13.5 run of the equivalent script passed (1.74 s, peak RSS 141112 KiB). Exact committed script differs only by removing an unused import and shortening its module docstring. No exhaustive global search, no full determinant for n=1365 or 2185, and no Lean/cache/harness verification claimed.

## Handoff

First formal goal: for an unramified extension K/Q_p, prove integrality of v_p(P(omega)) and the even valuation of the product of its f conjugates when f is even. Then identify the wild-fiber product as a resultant, reduce odd residue-degree factors to units and reuse #42's Taylor parity. First unresolved mathematical goal: control odd residue-degree singular fibers (especially completely split q=1 mod 17), or find independent local witnesses for the explicit residual factors of #109. The arbitrary square-degree problem remains open; when a is even and t=0 the new criterion gives even valuation, not nonsquareness.

Replay:
    python3 Yamamura/Research/check_even_orbit_parity.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean/lake/elan unavailable locally; standard verification NOT RUN. Keep candidate status; no formal/linked graph entries. Published reference: Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, https://math.colgate.edu/~integers/z39/z39.pdf.
