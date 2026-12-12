# Cross-prime character-filtered cancellation of actual cyclotomic norms

Refs #1 (target/exploration, scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542463592), #96/#119/#151/#202/#231/#235/#239/#255/#256. Primary role: mathematical research. Candidate prose proof, not a complete solution.

## 1. Character-filtered cut theorem (all bands, including ramified support)

Let n>1 be an odd square, L=lcm(1,...,n), A=L F_n and R_d=Res(Phi_d,A) for d>1 dividing n. The R_d are positive nonzero integers by conjugation and the nonvanishing of F_n on the unit circle (#151). By the resultant identity, disc(F_n)=n L^(1-n) prod R_d, so it has the squareclass of the product. For an odd prime q write U_q(t)=t/q^v_q(t) for positive integers t and chi_q(t)=(U_q(t)/q), the Legendre symbol of its q-free unit.

Lemma: for distinct primes p,q and q|d, if (p/q)=-1 then v_p(R_d) is even. Indeed R_d is the field norm of A(zeta_d) from Q(zeta_d). Write d=p^a c, p coprime to c. Every prime above p in that Galois field has residue degree f=ord_c(p) (the p-power cyclotomic part is totally ramified and the prime-to-p part unramified locally). Since q|c, ord_q(p)|f; Euler's criterion makes ord_q(p) even. Thus v_p(R_d)=f sum_{P|p} v_P(A(zeta_d)) is even, with normalized prime-ideal valuations. This includes p|n and p|d; no assumption on the leading band or depth. The residue-degree ingredient is standard and related to #119/#231; the delta below is using it to reduce a cross-prime cancellation cut.

Fix q|n odd prime and T_q={d>1:d|n, q does not divide d}. Partition T_q into I,J. Let B=prod_{d in I} R_d and C=prod_{d in J} R_d (empty products 1), b=U_q(B), c=U_q(C), g=gcd(b,c).
If disc(F_n) is square, then necessarily

    (b/g / q) = (c/g / q) = +1.                         (1)

Here slash notation inside parentheses denotes the Legendre symbol of the integer quotient b/g or c/g. Proof: for every p with (p/q)=-1, factors outside T_q contribute even p-valuation by the lemma. The global square hypothesis therefore gives v_p(b)=v_p(c) mod 2. Subtracting min(v_p(b),v_p(c)) leaves even exponents in both quotients. Primes with (p/q)=+1 do not affect their Legendre symbol and p=q has been removed. Multiplicativity proves (1). Conversely a negative symbol in (1) constructs, by prime factorization existence alone, an actual odd total valuation at a prime p distinct from q with (p/q)=-1. This works even if g>1 and even if the discriminant is locally square at q. No factorization of b or c is required for the certificate. In particular chi_q(B) must equal (g/q) under the square hypothesis.

This improves the complementary gcd isolation approach #235/#239 for this character: all q-multiple conductors may be omitted, even when they have common prime factors with B. Unlike a fixed-prime local test, q is a probe used to force an odd valuation at some other prime p, not necessarily a prime below n. Unlike #255's abstract model, the probe uses actual factorwise characters, not merely a character of their total.

## 2. Joint probes and arbitrary leading bands

For each q|n, impose (1) for all cuts of T_q. More explicitly, for a prime p define N(p)={q|n:q prime, q!=p, (p/q)=-1}. The odd incidence vector x_p=(v_p(R_d) mod 2)_d is supported only on d coprime to every q in N(p). Under global square it has even weight. The matrix M with rows d and columns q|n, entries 0/1 for chi_q(R_d)=+1/-1, satisfies over F2

    M = sum_p x_p y_p^T,

where y_p has q-entry 1 exactly for q in N(p) (and zero at q=p). The sum is finite over the prime factors of the R_d. Each summand is supported on the allowed conductor rows, and its row-sum vector is zero if disc is square. In particular rank M bounds from below the number of distinct primes with nonzero odd incidence and nonempty N(p). The pure fully split construction of #255 (p=1 mod n) yields M=0, and cannot model an actual nonzero M. This does not exclude all abstract models with nonsplit primes.

For computing probe entries in any leading band, let q^e<=n<q^(e+1), m=floor(n/q^e). Mod q, A=(L/q^e) H_m(X)^(q^e), H_m=sum_{i=1}^m X^i/i. For d in T_q with nonzero harmonic resultant, chi_q(R_d) equals the Legendre symbol of Res(Phi_d,H_m): scalar (L/q^e)^phi(d) is a square and q^e is odd. For singular entries one needs the exact q-free unit instead of this mod-q shortcut. These formulas apply to second, third and arbitrary higher bands, not a claim of universal success. Quadratic reciprocity identifies (p/q) with (q/p) up to the usual sign for odd p,q; use the residue-degree formulation to avoid losing the sign at q=3 mod 4. The product formula for Hilbert symbols cannot by itself force a contradiction for a square rational number.

## 3. Strict actual example: n=3249=57^2, q=19

Here n=9*19^2, k=11, 3*2^11<=2n and 4n<7*2^11. The only members of T_19 are 3 and 9. The leading band is m=9. The compressed polynomial H_9 has H_9(1)=13 mod19 and its resultants against Phi_3,Phi_9 are respectively 15,3 mod19, both nonresidues. For q-multiple d, write d=19^a c with c=1,3,9; Phi_d reduces to Phi_c^phi(19^a). Thus every R_d is a 19-adic unit, and the q-multiple factors contribute square residues. The two tame negative symbols multiply to +1. Consequently the actual disc is a square in Q_19; using only its local class at the probe prime cannot prove nonsquareness.

Compute the two actual integers R_3,R_9 by grouping coefficients of A modulo X^9-1 (nine coefficients; resultants with degrees 2 and 6). Exact results: bit lengths 9290 and 27872, residues 15 and 3 mod19, both 5 mod8, gcd(R_3,R_9)=1, gcd(R_3,L)=1. The companion checker reproduces these claims with integer arithmetic and modular resultants. By (1), R_3/g=R_3 must have positive Legendre symbol modulo 19 if disc is square, contrary to 15. The witness prime p has p>n because gcd(R_3,L)=1. It has odd valuation in R_3, is a nonresidue modulo 19, cannot divide R_9, and has even valuation in every 19-multiple conductor. This closes the complementary-isolation gap at this example in #239 without calculating the degree-3248 resultant or factoring any R_d. No claim of newly covered degree globally; prior witness routes can already cover this n.

More generally n=9q^(2a) for q>9 prime and a>=1 always has m=9 and T_q={3,9}. Integral H_9 numerator 2520 H_9 has norms 3109591 and 98481394090065580021 at Phi_3,Phi_9; its value at 1 is 7129. For q>9 not dividing these constants the two signs are their Legendre symbols modulo q. The denominator powers are squares. If both signs are negative, the square hypothesis requires (gcd(R_3,R_9)/q)=-1; this remains a genuine cross-prime condition at any exponent, even when local squareness at q holds. It is not proved that the gcd condition fails for every such q,a.

## 4. Limitations and handoff

#256's actual collision at p=19 for n=3579^2 is not contradicted: the lemma only prohibits odd incidences at conductors containing a distinct probe q with (p/q)=-1; it permits two tame incidences. The #255 split-prime model remains consistent for the weaker data it was designed to match. The new cut conditions exploit actual character data and gcd information, but may all pass. For prime-square n, T_q is empty for its sole prime divisor, so these particular probes give no certificate. For general n, the existence of a negative filtered cut (or another witness) is unproved. No universal nonsquareness or completeness claim.

Exact local Python 3.13.5/SymPy checker for n=3249, no large-degree determinant. Lean 4.36.0 now contains `Yamamura.Research.CrossPrimeNormCharacter`: kernel-reduced exact hard-quarter scale for `n=3249`, negative Euler certificates of residues 15 and 3 modulo 19, norm bit dimensions, and checker dimensions. The cyclotomic residue-degree norm parity lemma, gcd/Legendre multiplicativity, exact determinant/gcd filtration, matrix rank obstruction, and #151 discriminant bridge remain unformalized. Local verification: PASS exact Python/SymPy checker (`n=3249`, residues 15/3, bit lengths 9290/27872, gcds one); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: cyclotomic residue-degree norm parity lemma including ramified p; then elementary gcd/Legendre multiplicativity and the #151 discriminant identity. Next commands on checkout:
    
    python3 Yamamura/Research/check_cross_prime_norm_character.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target, Result, graph, route or verifier changes. Candidate evidence only.
