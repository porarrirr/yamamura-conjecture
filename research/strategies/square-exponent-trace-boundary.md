# Exact p-adic trace-boundary reduction for odd square degrees

Refs #1 (target, exploration; scope comment https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542016409), #151, #174, #202, #213, #227, #228. Primary role: mathematical research. Concurrent #240 overlaps the nonsingular orbit-boundary idea; the main delta here is a polynomial pushforward formulation and an exact p-adic Hensel-factor extension retaining the singular part. #56/#137 already give other singular norm algorithms; no replacement of those algorithms is claimed. Candidate prose proof, not Lean-verified.

## Claim and proof

Let s>1 be odd, n=s^2, F_n=1+sum_{j=1}^n X^j/j, G_j=1+X+...+X^(j-1), and p be any odd prime. For 1<=e with q=p^e<=n<pq, set m=floor(n/q) and h=m sum_{j=1}^m X^(j-1)/j in F_p[X]. This is monic with nonzero constant. Set A=q F_n in Z_p[X]. The derivative-resultant identity and n=1 mod 4 give disc(F_n)=n q^(-(n-1)) Res(G_n,A), so the rational discriminant has precisely the local squareclass of Res(G_n,A). The resultant is nonzero by the positivity/separability argument (see #151/#124).

Reduction gives A mod p=(X h/m)^q: only terms indexed by multiples of q survive. The factors h^q and m^(-q) X^q are coprime. The monic-factor form of Hensel's lemma over Z_p supplies a monic B with B mod p=h^q and a polynomial C with C mod p=m^(-q) X^q such that A=BC. This lemma allows a nonmonic cofactor; one can lift B by the usual Bezout correction, with each correction of degree <deg B. Then Res(G_n,C) mod p=(m^(-q))^(n-1), since G_n(0)=1 and n is odd. It is a nonzero square, hence Res(G_n,C) is a square in Q_p. Consequently [disc(F_n)]=[Res(B,G_n)] in Q_p^*/Q_p^{*2}, even for p|n and repeated or singular h. For m=1 use B=1 and the empty resultant 1. For p>n instead take B=nF_n, monic with unit constant term; the same squareclass equality follows by scalar multiplication by n^(n-1).

For odd j define D_0(T)=2, D_1(T)=T, D_(k+1)(T)=T D_k(T)-D_(k-1)(T), and K_j(T)=1+sum_{k=1}^{(j-1)/2}D_k(T). For every nonzero alpha,
D_k(alpha+alpha^(-1))=alpha^k+alpha^(-k)
by induction, and G_j(alpha)=alpha^((j-1)/2)K_j(alpha+alpha^(-1)).
The composition identity G_(s^2)(X)=G_s(X)G_s(X^s) gives
G_n(alpha)=alpha^((n-1)/2) K_s(t) K_s(D_s(t)), t=alpha+alpha^(-1).

For any monic B with unit constant in Z_p[X], define T_B(T)=prod_alpha(T-alpha-alpha^(-1)) and U_B(T)=prod_alpha(T-D_s(alpha+alpha^(-1))), both with root multiplicities. Their coefficients are in Z_p (integrality of roots and inverses, and symmetric functions; alternatively use determinants of multiplication in the finite free quotient algebra). In particular
Res(B,G_n)=(((-1)^deg(B)) B(0))^((n-1)/2) Res(T_B U_B,K_s).
The scalar is a square, as (n-1)/2 is even. Thus the exact, all-depth formula is

    [disc(F_(s^2))] = [Res(T_B U_B,K_s)].

This includes singular and ramified p, as well as p>n, with the choice of B above. No division by a potentially zero G_s, no assumption on the squarefreeness of h, no local root choice, and no assumption p does not divide s are needed. The p-adic resultant is nonzero by the original resultant identity. The formula alone does not bound the precision or the degree of the Hensel lift.

## Small residue boundary (over F_p)

Define T=T_h, U=U_h by the same products for the degree-(m-1) polynomial h. Their computation is factorization-free up to the final parity extraction:
T is the monic normalization of Res_X(h, X^2-T X+1), since its leading coefficient is h(0).
U=Res_T(T(T), Y-D_s(T)), with Y renamed to T.
These identities hold with repeated roots and noninjective power maps. Reduce D_s modulo T before the second resultant.

The trace product W_B=T_B U_B reduces to (TU)^q. In particular the true discriminant is a p-adic unit times a square when gcd(TU,K_s)=1, and its quadratic character is
    chi_p(Res(TU,K_s)) = chi_p(Res(E,K_s)),
where E is the monic product of the irreducible factors of TU occurring to odd multiplicity. Proof: the exact identity above, q odd, and multiplicativity. E has even degree (deg(TU)=2(m-1)). Common factors and all even multiplicities cancel only for nonzero character values. This is an algebraic version of the boundary computation concurrent with #240, rather than a separate new nonsingular existence theorem. A closed boundary E=1 forces a square only if gcd(TU,K_s)=1.

This is not always computationally cheaper than #202: the two trace polynomials before cancellation have total degree 2(m-1). The gain is that after cancellation one computes the character using E, with degree possibly much smaller; K_s is the square-root exponent centered sum rather than G_n. Binary Dickson recurrences or modular geometric sums can be used for very large s. The supplied checker deliberately uses a linear recurrence for K_s and binary geometric sums for the independent direct control.

## Singular projection without losing multiplicities

For every irreducible f of TU, let a_f be its multiplicity. Hensel factor W_B into monic blocks W_f reducing to f^(q a_f). Let S be the set of f dividing K_s mod p. The blocks with f outside S have unit resultants. Their product has squareclass determined by the nonsingular part of E: the product of those f outside S for which a_f is odd. The exact identity becomes

    [disc(F_n)] = [U_0] * product_(f in S) [Res(W_f,K_s)],

where the unit U_0 has residue character equal to chi_p(Res(product_(f outside S, a_f odd) f,K_s)). For an irreducible f of degree d, v_p Res(W_f,K_s) is a multiple of d: extend scalars to the degree-d unramified extension, split the residue f into distinct linear factors, Hensel-lift the resulting coprime power factors, and note that the d cluster resultants are conjugate and their product is the field norm of one of them. Each cluster resultant belongs to that extension, so its valuation is an integer. Thus only odd-degree singular trace blocks can affect valuation parity. Even-degree blocks may still affect the p-free unit character; do not discard them for the unit test.

If p does not divide s, G_s(X) and G_s(X^s) are coprime in F_p[X]: a root of the first has alpha^s=1, and G_s(1)=s is nonzero. Thus a singular harmonic root belongs to exactly one of the two original geometric factors; in trace variables the same conclusion must be applied rootwise, not after aggregating different roots. This separates two singular mechanisms. It does not force the total valuation to be odd.

## Exact controls and new failure

Python 3.13.5 / SymPy 1.14.0, local replay:
    python3 Yamamura/Research/check_square_exponent_trace_boundary.py

1000 finite-field identity comparisons (88 singular, 80 repeated-h cases); 84 genuinely admissible square/band tuples (1 ramified), 33 nonsingular tuples with boundary degree reduced, 21 empty boundaries, 5 negative-character tuples with boundary savings. Also 16 synthetic repeated/collapsing-power controls and six difficult-quarter negative-character examples with boundary savings. For instance n=24649=157^2, p=17, e=3, m=5: direct residue 5, character -1, boundary degree 4 instead of 8. These are independent checks of the exact polynomial identity, not new finite-range coverage claims.

A genuine singular control in the difficult quarter is n=12321=111^2, p=37, e=2, m=9. TU has singular trace factors t+1 and t-2 of multiplicity two each; the full gcd with K_s has degree four, but the parity boundary E is coprime to K_s and Res(E,K_s)=23 mod 37 is a nonresidue. The true leading-band resultant is zero. Hence testing only E for nonsingularity would erase a genuine singular contribution even when its remaining boundary sign is negative. No claim that the actual discriminant is a local square at 37 is made, since the singular valuation/unit factors have not been computed here. A smaller n=625,p=11,e=2,m=5 control has E=1 and a genuine singular trace root.

Local replay output: 9.51s internal, 10.65s elapsed, 133396 KiB peak RSS. The p-adic Hensel-factor theorem and singular valuation divisibility are prose proofs, not finite computational checks. The replay tests the residue formulas only.

## Pointwise gap and route audit

- #151/#174/#202 provide exact band formulas; #213 and #222 give finite variable-prime evidence, not a general existence theorem.
- #5/#52 and #142 exclude fixed finite local sets and uniformly very short near-power windows. #227 reports Lean-checked mod-8 classes (3,7,1,5); for b=6 and n=s^2 the discriminant is already a square in Q_2, so higher 2-adic precision cannot produce a nonsquare.
- Negative Jacobi symbols of auxiliary cyclotomic values need actual band/order admissibility and a nonzero residue. Concurrent #233 obstructs bounded-index signed order pools, #240 gives an oversized-order obstruction, and #234/#238 give actual/auxiliary norm transfer counterexamples. Existence of an auxiliary primitive negative prime is not existence of a witness for the true discriminant.
- #228 reports a power-saving exception-count candidate; an upper bound growing with s still permits infinitely many exceptions. #241 treats even-exponent offsets, #242/#243 give alternate odd-inertia criteria, without resolving prime selection.
- G_n(1)=n is a rational square. Harmonic identity-fiber valuations and ramification can contribute a witness (see #116/#231), but no general odd-parity statement follows from n alone.

The remaining pointwise obligation is: for every hard-quarter s, select an odd prime p whose nonsingular boundary sign is negative, or whose singular Hensel-block product (including U_0) is locally nonsquare. The exact formula handles both mechanisms for any p, but does not establish existence. No proof or refutation of Yamamura is claimed, and no graph, active route, Target or Result edits are made.

## Formalization handoff

First formal goal: G_(s*s)=G_s*(G_s.comp X^s), then the centered Dickson identity and the monic pushforward norm product (including repeated factors). Next the nonmonic-cofactor Hensel lift over Z_p and unramified norm valuation divisibility, then connect to #151/#202. Lean/lake/elan unavailable; git ls-remote failed DNS. Lean, cache, repository tests and verifier NOT RUN. Open as draft per AGENTS.md. Next commands on fresh checkout:
    python3 Yamamura/Research/check_square_exponent_trace_boundary.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
