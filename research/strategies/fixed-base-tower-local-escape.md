# Fixed-base prime-power towers escape fixed local witness sets

Refs #1 (target/exploration), #2, #4/#52 (dyadic classes), #23 (adaptive modulus), #55 (varying prime base with fixed exponent), #51 (syndetic positive witnesses). Primary role: refutation research. This is an obstruction to fixed local coverage, not a counterexample to Yamamura. Candidate prose proof, not Lean-checked. No target, graph or route changes.

## New theorem

Let S be any finite set of odd primes, and define

    M = lcm_{p in S} (p, p^1-1, ..., p^(p-2)-1),

with M=1 for empty S. Write D_n=disc(F_n), and let E be any positive integer for which u^(2E)=1 mod M for every unit u mod M (for M>1 one can take lambda(M)/gcd(2,lambda(M))). Then for every odd prime q not dividing M, the degrees n=q^(2Et) are local squares at all p in S and at q, for all sufficiently large positive t. The threshold merely ensures n>=max(S); the q-adic statement is unconditional for all t>=1. Moreover the set of t for which they are also local squares at 2 has natural density

    w=log(7/6)/log(2)>0

and bounded gaps. Thus among ALL positive exponents k, the relative lower natural density of k with D_(q^(2k)) square at S union {2,q} is at least w/E. This works for every prime base outside a fixed finite exceptional set, not just a sequence of changing bases.

Stronger: for every prime q>max(S union {2}) with q^2=1 mod M, the local square conditions at S union {q} hold for EVERY positive exponent k. With 2 included, the escaping exponents have exact natural density w. The set of prime bases with this property has relative prime density at least # {u mod M: u^2=1}/phi(M) by the prime number theorem in fixed arithmetic progressions (take the density as 1 if M=1). In particular infinitely many fixed prime-base towers have the same exact exponent density of local escape. Unlike #55, the base is fixed and the exponent varies; unlike #52, the degrees cannot be chosen freely in thick intervals. Unlike #51, this is about simultaneous failures of all prescribed primes, including the prime base itself.

## Proof

For an odd square n let G_n=1+X+...+X^(n-1). For p<=n odd, choose p^e<=n<p^(e+1), m=floor(n/p^e). Over Z_(p), the normalized polynomial A=p^e F_n is integral and reduces to H_m(X)^(p^e) where H_m=sum_(j=1)^m X^j/j in F_p[X]. The derivative/resultant identity gives

    D_n = n (p^e)^(-(n-1)) Res(G_n,A).

Here the prefactor is a rational square. Resultants against the monic G_n commute with reduction; hence a nonzero square residue for Res(G_n,H_m) suffices, by multiplicativity, Frobenius and Hensel.

Suppose n=1 mod M. For p in S, the nonzero roots alpha of H_m have degree at most m-1<=p-2 over F_p: strip its simple factor X (the coefficient of X is 1), then use its degree. Thus alpha^(n-1)=1, since alpha belongs to a field of size p^d for some 1<=d<=p-2 and p^d-1 divides M. For alpha!=0,1 this implies G_n(alpha)=1. At alpha=0 the value is 1, and at alpha=1 the value is n=1 mod p. By the resultant root product with multiplicities, and because n-1 is even,

    Res(G_n,H_m) = lc(H_m)^(n-1)

in F_p. This is a nonzero square; repeated roots require no separability assumption. Therefore D_n is a nonzero square in Q_p. The exponent congruence q^(2E)=1 mod M guarantees this for every t; q^2=1 gives E=1 for the chosen q.

At p=q the degree n is itself q^(2k), so the reduction of n F_n is X^n. The resultant Res(G_n,X^n)=1 since n is odd and G_n(0)=1. Its prefactor n/n^(n-1) is square and the resultant residue 1 is a unit. This proves the local claim at the base, without assuming q is in the fixed set.

The dyadic identity from #4/#52 is Res(G_n,Q F_n)=3,7,1,5 mod 8 in the four successive quarter bands [Q,5Q/4), [5Q/4,3Q/2), [3Q/2,7Q/4), [7Q/4,2Q), with Q=2^floor(log_2 n), for odd n>=9. For square n the scalar prefactor is square and the normalized resultant is odd, so precisely the third quarter is a local square. For n=q^(2Et), the fractional part of log_2 n is {2Et log_2 q}. This is an irrational rotation because q is an odd prime. Its exact equidistribution gives density w for the interval [log_2(3/2),log_2(7/4)); neither endpoints nor the initial finite prefix affect the result. Return times have bounded gaps: choose h with 0<||2Eh log_2 q||<w/2 by Dirichlet approximation. The multiples jh, 0<=j<=ceil(1/||2Eh log_2 q||), form a mesh of circle phases of size less than w, up to reflection. Every translated mesh meets the interval. Thus each sufficiently late t has a bounded-distance escape, with the same bound for all starting t for fixed q,E. The lower density w/E among all k follows by embedding this progression. For q^2=1 the equivalence at 2 holds for every k, giving exact w. Dirichlet/PNT in AP supplies the stated prime-base density because the reduced residue classes u with u^2=1 are nonempty (at least 1) and finite.

## Adaptive period and finite certificates

The universal M can be replaced by any positive multiple of every p in S and every nonzero root order of every H_m at p. This is a finite certificate, with no requirement that the period be minimal. In fact for monic h=H_m/(X lc(H_m)), p|M ensures multiplicity at least p for all roots of X^M-1; removing X-1 still leaves multiplicity >=p-1, greater than or equal to each multiplicity in h (deg h<=p-2). Thus h divides G_M and X^M=1 mod h. One can independently verify both identities by binary geometric doubling, without factoring h or constructing the degree-M polynomial. For n=1 mod M, G_n=1 mod h in this quotient. The checker uses this stronger quotient identity, rather than only a square character.

Exact periods and example bases:

| S | M | q | E used |
| --- | ---: | ---: | ---: |
| 3,5,7 | 16800 | 449 | 1 |
| 3,5,7 | 16800 | 23 | 30 |
| 3,5,7,11 | 2446346921507042400 | 22518007329831551 | 1 |

For the last prime, q-1=2*5^2*19*37*43*353*3221*13103, each factor trial-division certified and Lucas base 13 proves q prime. The first escape k=1 is independently exact: n=507060654106347457266566035065601, with 6Q<=4n<7Q. The first example also escapes at k=1, n=201601. For q=23 the larger period for S including 11 has q^(2*188370)=1 mod M; the coarser universal step 31269420 also passes the modular check, without constructing the huge degree.

Python 3.13.5 standard library replay: 36 complete-band quotient period checks (including repeated controls), 1000 actual degree-local quotient controls, and three 100-index exact dyadic sweeps (23,20,22 escapes). These finite counts are controls, not the basis of the asymptotic density. All passed. Run:

    python3 Yamamura/Research/check_fixed_base_tower_escape.py

Lean/lake/elan absent; Lean, cache, repository unit tests and verifier NOT RUN. First formal goal: over a finite field, for each nonzero root of h whose order divides M, prove G_n(alpha)=1 under n=1 mod M, handling alpha=1 via p|M; then resultant root product and reduction as in #2/#151, dyadic identity and irrational rotation. Next:

    lake exe cache get
    python3 Yamamura/Research/check_fixed_base_tower_escape.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining mathematical obstacle: show a witness whose prime is allowed to grow with k, or prove a global nonsquare theorem, even for the fixed base q and the indicated progression. The theorem does not show that D_n is a rational square or rule out all local primes. #51 is consistent with this result: primes outside the prescribed set can give syndetic witnesses on every exponent progression. The new obstruction rules out any proof relying on a fixed finite prime list plus the base for every exponent of almost every fixed prime-base tower. No claim of literature priority.
