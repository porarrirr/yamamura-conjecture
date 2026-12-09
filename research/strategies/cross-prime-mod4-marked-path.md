# Cross-prime mod-4 cancellation paths and complete fifth-band 19-adic prefix classification

Refs #1 (target/exploration; scope comment https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542583199), #96/#151/#202/#227/#231/#234/#235/#255/#256/#259. Primary role: mathematical research. Prose candidate, not an integrated endpoint. The exact new delta is a depth-four resolution of the two open prefix cells in #256 and a necessary cross-prime path with restricted endpoint labels. No new finite-range coverage claimed.

## 1. Setup and square hypothesis

Let n=s² be an odd square in the third dyadic quarter, L=lcm(1,...,n), F=1+sum X^j/j, R_d=Res(Phi_d,L F) for 1<d|n. By #151, disc(F) has the squareclass of P=prod R_d, and all R_d are positive odd integers. The factorwise mod-8 formula of #96 gives R_d in {1,5} mod 8, in particular R_d=1 mod 4. Assume for contradiction that P is square; then every prime has an even number of odd-valuation factors. We do not assume disjoint support, private primes, or independence of actual norm squareclasses.

## 2. Resolve the two remaining 19-adic cells of #256

Assume 3|s, 19∤s, 5*19^e<=n<6*19^e. For hard odd squares this requires e>=5: for e=1 there is no odd square between 95 and 114; for e=2,3,4 the entire band misses the third dyadic quarter (check endpoints). By #256, exactly two critical roots are singular, the 19-adic roots of unity a,b of orders 3,9 reducing to 7,17. Put U=19^e F, u=U(a), v=U(b). Only R_3,R_9 have positive 19-valuation, respectively v_19(u), v_19(v). The nonsingular product has negative unit character (the norm calculation in #256). Consequently local squareness is equivalent to even total valuation and Legendre symbol -1 for the product of the two normalized critical units. Replacing U by L F multiplies the whole product by a unit square.

For 1<=h<=e, T=floor(n/19^(e-h+1)), and z=a or b, the following identity holds modulo 19^h:

    U(z) = sum_{j=1}^T 19^(h-1-v_19(j)) z^j / (j/19^v_19(j)).

Proof: the constant 19^e vanishes; terms whose indices are not divisible by 19^(e-h+1) have valuation at least h. In the remaining terms substitute k=19^(e-h+1)j. Since z has order dividing 18, raising z to any power of 19 fixes it. Also j<6*19^(h-1) and hence v_19(j)<=h-1. The denominators are units. This is an exact identity at the stated precision, independent of the low digits of n and e. Hensel lifting is unique because 19 is coprime to 3 and 9.

Write A=floor(n/19^(e-1)), B=floor(n/19^(e-2)), C=floor(n/19^(e-3)). #256 classifies A in 95..113 except A=96,104. With h=3, the two roots modulo 6859 are 2819 and 1689. For A=96, the values of u/361 mod19 as B runs from 1824 to 1842 are

    6 13 9 3 0 6 3 4 3 1 15 16 5 7 1 15 0 4 3

and v has valuation exactly one. For A=104, the values of v/361 mod19 as B runs from 1976 to 1994 are

    18 6 18 2 7 18 6 13 15 3 17 14 10 13 2 1 10 2 15

and u has valuation exactly one. Thus 36 of the 38 third-prefix cells have valuations (2,1) or (1,2) and certify odd total valuation. Only B=1828,1840 remain.

With h=4 the roots modulo 130321 are 2819 and 97715. For both remaining B values, every fourth-prefix cell has (v_19(u),v_19(v))=(3,1). The locally square cells are exactly:

- B=1828: C in {34736,34742,34743,34745,34747,34748}.
- B=1840: C in {34961,34962,34964,34967,34971,34976,34977}.

The other 25 fourth-prefix cells are nonsquare by the unit condition, not valuation parity. All entries follow by the displayed finite sum and Euler's criterion; the accompanying checker supplies the complete integer arithmetic, including all 38 fourth-prefix cells and Hensel lifts. Combined with #256 this is a complete local classification at 19 under the stated hard-quarter/fifth-band hypotheses, with no unresolved deeper prefix. A hypothetical rational square must lie in one of the seven shallow square cells of #256 or one of these thirteen deeper cells. In every surviving cell, both marked factor valuations are odd (1,1 or 3,1).

Exact hard-quarter controls:
- s=3549, n=12595401, e=5, A=96, B=1836: u=1805, v=5833 mod 6859; valuations 2,1. Hence v_19(disc(F))=3+5(1-n) is odd.
- s=726176031357, e=18, C=34736: valuations 3,1 and total local square.
- s=726134219001, e=18, C=34732: valuations 3,1 but negative total unit character.

These are local certificates, not counterexamples to the global conjecture.

## 3. Cross-prime reciprocity/graph constraint

For each rational prime q=3 mod4, pair the distinct vertices d>1 with v_q(R_d) odd arbitrarily, under the square hypothesis. Draw an edge labelled q for each pair. Edges may be parallel, and a single q can label several disjoint edges. All odd primes q have finite support since the R_d are nonzero integers. The character (-1/q), or equivalently reduction of positive R_d modulo 4, shows that the degree at every vertex of this multigraph is even: the number of odd valuations at q=3 mod4 is even because R_d=1 mod4. Thus every edge lies on a cycle. Proof without graph-theory prerequisites: removing any one edge leaves precisely its endpoints of odd degree; if those endpoints were in distinct components, summing degrees in either component would contradict the handshaking identity.

For every local-square cell of section 2, the prime 19 contributes exactly the single edge 3--9, since it is 3 mod4 and exactly those two valuations are odd. Delete that edge. A necessary global condition is a path from vertex 3 to vertex 9 labelled entirely by primes q!=19, q=3 mod4, each sharing odd valuations at its two endpoints. In particular the 19 collision cannot be a bridge. This is additional to the (2/q) marked-vertex graph of #96/#255: it uses the independent character (-1/q) and an observed actual edge, not a prohibition on that edge. It applies at arbitrary bands and also at primes dividing n. More generally an actual prime with precisely two odd-valuation factors and q=3 mod4 forces such a replacement path. A provable over-approximation of all possible other edges that disconnects the endpoints would contradict global squareness.

## 4. Endpoint restrictions across bands

For q!=19, q=3 mod4, q∤n, q<=n, define m=floor(n/q^f) with q^f<=n<q^(f+1). Then m<q and divisibility of R_d implies a common root of H_m=sum_{j=1}^m X^j/j and Phi_d mod q. If v_q(R_d) is odd, at least one common Frobenius orbit has odd residue degree (norm valuation formula, #231). Thus a possible edge incident to 3 or 9 under the square hypothesis needs a second distinct conductor of odd residue degree. This excludes a prime with only a single eligible odd-degree orbit, even when it has positive valuation at the first conductor.

For m=1..5, the exact integer resultants of J_m=lcm(1,...,m)*H_m/X with Phi_3 and Phi_9 are the following, credited to #256 and checked independently:

    m    R3 proxy    R9 proxy
    1    1           1
    2    3           57
    3    13          69697
    4    103         1978957
    5    2299        34453406629

The last two R9 proxies factor as 73*27109 and 19*829*2187379; 2299=11²*19. All displayed prime factors are trial-division certified in the checker.

At vertex 3, for m<=5 the only candidates congruent to 3 mod4 besides 19 and the excluded ramified prime 3 are 11 and 103. The order of 11 modulo 3 is even, so odd valuation is impossible. At 103, m=4, H_4/X is a scalar times (X-46)(X²+13X-18). The quadratic is irreducible, and 46 has order 3. There is only one eligible odd-degree orbit, hence no edge under the square hypothesis. Therefore the replacement path MUST begin at a prime q satisfying one of:
    q|n; q>n; or q<=n with leading band m>=6.
It also satisfies q=3 mod4, q!=19, and has odd valuation at R_3. For q∤n, odd residue degree of the order-3 conductor implies q=1 mod3, hence q=7 mod12.

At vertex 9, the only unramified q=3 mod4 in m<=5 besides 19 is q=2187379 in m=5. Here H_5/X is a scalar times
    (X-700621)(X-258737)(X²-681175X+728192).
The quadratic is irreducible; the linear roots have exact orders 1093689=27*40507 and 9 respectively. In order to have any second conductor of odd valuation, 1093689 must divide n, hence 9*40507 must divide s since n=s². This shows that unless 364563|s the replacement path must also end at a ramified prime, above-degree prime, or band >=6. If the exceptional case is used, its only possible other vertex is 1093689. These conditions concern actual odd valuations, not merely eligible residues; no sufficiency is asserted.

The theorem allows all higher bands and above-degree primes. It constrains a global square by a path involving other primes, rather than by listing independent local tests.

## 5. Limit and explicit consistency model

The new constraint is not yet a contradiction. In the abstract setting of #255 a model can accommodate the 19 edge by choosing a distinct split prime r>n with r=1 mod n and r=7 mod8 (CRT and Dirichlet; also choose r coprime to 19). Put 19*r in each of the abstract factors 3,9, pair all other marked vertices with split primes 5 mod8 as in #255, and give other factors value 1. The two special factors are 5 mod8 and their product is square; the mod-4 graph now has a parallel return edge r. The total product is a square, so all local characters of the product are trivial. This is a model of the displayed parity, split-order, endpoint and dyadic constraints, not actual evaluations, factor heights, individual unit profiles or all other constraints in the repository. It does not contradict #256 or Yamamura. The missing theorem is to rule out every actual return path at high-band/ramified/above-degree primes, or produce a witness elsewhere for every n. No finite collection of local conditions has been claimed sufficient.

## Verification and handoff

Local standalone Python 3.13 / SymPy 1.14.0 replay PASS: 38 third-prefix cells (36 odd valuation), 38 fourth-prefix cells (13 local squares), 3 hard-square controls, 10 band resultants, endpoint factorizations, exact orders and trial division. Replay:
    python3 Yamamura/Research/check_cross_prime_mod4_path.py

Lean 4.36.0 now contains `Yamamura.Research.CrossPrimeMod4MarkedPath`: kernel-reduced exact prefix-scan counts, exceptional endpoint factorization/congruences, return-prime mod-4 examples, and checker dimensions. The mod-4 parity graph lemma, edge-deletion path, finite prefix truncation, resultant-factorization certificates, exact endpoint orders, and abstract-model comparison remain unformalized. Local verification: PASS exact Python/SymPy checker (38 third-prefix cells, 38 fourth-prefix cells, 3 hard-square controls, 10 band resultants, endpoint factorizations and orders); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: parity of the degree at each vertex from R_d=1 mod4, then the graph edge-deletion path lemma; compose with #96 and #231. Also formalize the finite prefix truncation identity and arithmetic certificate in section 2. Next commands after checkout: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No Target, Result, graph, active route, toolchain or verifier changes. Candidate only; draft PR.
