# Joint height barrier for invisible actual harmonic squareclasses

Refs #1 (target/exploration, scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550422909), #248/#323/#338/#342/#396/#397/#402/#407/#418/#419/#420/#421. Primary role: mathematical research. Credit #397/#402/#418 for the actual Smith representatives and #418 for its elementary quadratic lower bound. No changes to fixed Target, Result, graph, STATUS, route or verifier.

## Exact unconditional paper theorem

Fix odd n>1, A=L F_n, L=lcm(1,...,n), and D={d>1:d|n}. For d in D take the ACTUAL positive norm R_d=Res(Phi_d,A). Positivity follows by conjugate pairing and nonvanishing by the harmonic integral (Re F_n(z)>=1-log 2 at nonidentity nth roots). Let V be the F_2-span of their rational squareclasses, using positive squarefree representatives K. For a cutoff Y>=2 let U be the kernel of the map V -> product_{p<=Y} Q_p^*/Q_p^* (include p=2). This is a linear map; it includes valuations AND normalized units, not just the valuation matrix. For any r-dimensional subspace W of U (r fixed >=1), put M=lcm_{K in W} K. Every K is 1 mod 8 and every prime dividing M is >Y. Define u_r by Dickman's rho(u_r)=2^(-r).

Theorem. For each fixed r>=1 and epsilon>0, uniformly for all n and all such W, for sufficiently large Y in terms of r and epsilon,
    M > Y^(4 u_r - epsilon).
There is additionally the lower bound
    M > Y^((2-2^(1-r))*(4 sqrt(e)-epsilon)).
Here e is Euler's number, not the local band exponent. Take the larger bound. The theorem does not assume a distribution of n, GRH, or independence of actual conductor norms. The hypotheses of the rank bound specify actual globally independent squareclasses; independence cannot be inferred just from local invisibility.

Proof. Every K in W is odd, positive and squarefree, K=1 mod8, coprime to all primes <=Y. For each such prime the local square condition implies chi_K(p)=1 for the Kronecker character chi_K=(K/.) (also p=2). For K>1 this is a primitive nonprincipal quadratic Dirichlet character of conductor K, hence cubefree modulus. For K=1 use the constant character. At every positive integer m the sum S(m)=sum_{K in W} chi_K(m) is nonnegative: the K coprime to m form a subgroup W_m, and on that subgroup K -> chi_K(m) is a homomorphism to {+1,-1}; the other terms are zero. Thus S(m) is 0 or |W_m|. At every Y-smooth m, S(m)=2^r by complete multiplicativity.

Suppose M<=Y^beta with beta=4u_r-epsilon. We may reduce epsilon so beta>4. Choose fixed u with beta/4<u<u_r and X=floor(Y^u). For each nontrivial K|M, Burgess's cubefree-modulus bound (see e.g. Hasanalizade et al., Explicit Burgess inequalities for cubefree moduli, arXiv:2511.17778) gives, for fixed integer h>=2 and eta>0,
    |sum_{m<=X} chi_K(m)| <<_{h,eta} X^(1-1/h) K^((h+1)/(4h^2)+eta).
Choose h large enough that beta*(h+1)/(4h)<u, then eta small enough to make the exponent after dividing by X strictly negative as a power of Y. This is uniform for all K|M. Since r is fixed, summing yields sum_{m<=X} S(m)=X+o(X). On the other hand it is >=2^r Psi(X,Y). The fixed-u Dickman-de Bruijn asymptotic Psi(Y^u,Y)/Y^u -> rho(u) now contradicts rho(u)>2^(-r). All estimates concern the SAME fixed actual degree and character set, and uniformity comes from the common height bound; no moving-degree density is used.

For r=1, u_1=sqrt(e), since rho(u)=1-log u for 1<=u<=2. Apply this case to each nonidentity K in W. Each prime of M appears in exactly half the K in W because its valuation parity is a nonzero linear functional. Hence product_{K in W} K = M^(2^(r-1)), which gives the second bound by multiplication. QED.

## Actual Smith and witness consequences

For a basis of W given by actual subsets B_i of D, let Q_i be their alternating Smith representative from #402/#418. The canonical K_i divides Q_i and M=lcm_i K_i divides lcm_i Q_i (also divides lcm of #397 energies). Consequently the theorem bounds the size of the actual invisible subspace: if the lcm of the compressed representatives of r proposed invisible independent relations is at most the displayed threshold, they cannot be independent. Equivalently, an independent such family below the threshold must have at least one local witness for one of its ACTUAL block products. The nonnegativity argument is necessary: extending every character to the same modulus and silently dropping integers not coprime to it would not justify the smooth-count inequality.

For n=s^2 odd, disc(F_n) = n Res(G_n,F_n) (sign +), so its squareclass is that of the full actual product P and of Q_D. Take Y=n. If every prime <=n is locally square, then either K_D=1 or K_D > n^(4 sqrt(e)-epsilon), and Q_D and the actual exponent N of #418/#420 also exceed that bound. This improves #418's (n+1)^2 asymptotic barrier to exponent 6.594885... and gives simultaneous bounds for invisible cut relations. It excludes the entire nontrivial-kernel escape range 1<K_D<=n^(4sqrt(e)-epsilon) for sufficiently large n. It does NOT exclude K_D=1, and does not assert any uniform upper bound on Q_D, N or M. If K_D=1 the full relation is zero, not a basis vector of W. Do not infer global independence from the lower bound.

Further, Pollack, Bounds for the first several prime character nonresidues, Theorem 1.1 (https://arxiv.org/abs/1508.05035; Proc. AMS DOI 10.1090/proc/13432), proves uniformly for all sufficiently large moduli K and nontrivial characters that more than K^kappa primes <=K^(1/(4sqrt(e))+eta) have character outside {0,1}. For positive K_D=1 mod8, 1<K_D<=n^(4sqrt(e)-epsilon), choose eta>0 so (4sqrt(e)-epsilon)*(1/(4sqrt(e))+eta)<1 (reduce epsilon if needed). For sufficiently large K_D this gives >K_D^kappa distinct actual unit-character witnesses <=n, not merely one. Each such p is coprime to K_D and (K_D/p)=-1, so the rational discriminant is nonsquare in Q_p even if its valuation is nonzero even. This is an application to the ACTUAL compressed squarefree kernel, not the exponentially large auxiliary Band-2 seed of #248/#419. No assertion of the required height bound for all hard degrees.

## Independent arithmetic controls (not the main theorem)

The companion Python checker computes exact actual norms at n=9, verifies their full squarefree character span (including noncoprime arguments), and independently computes the full critical resultant at hard n=49, confirming its two Band-2 signs. Three abstract sign-algebra stress controls are explicitly only tests of the algebraic identity, not substitutes for harmonic norms. Five individual exact hard-degree Band-2 witnesses beyond the root cutoff of #399 are included: (s,p)=(80265,2147490089),(80267,2147597339),(80269,2147704171),(113513,4295067079),(113515,4295218429). No claim of priority or exhaustive new coverage. At exponent-one Band 2, A mod p=(L/p)(X^p+X^(2p)/2), so Res(G_n,A) has the sign of (2^n+1)/3 by permutation of nth roots and the even exponent n-1. Trial division checks each p prime and exact modular arithmetic checks negative Euler/Jacobi signs. These finite certificates do not establish the asymptotic height theorem or universal nonsquareness.

Lean 4.36.0 now compiles `Yamamura.Research.JointInvisibleHeight`: kernel-checked finite counting inequality plus exact hard-degree dimensions of independent Band-2 certificates and replay dimensions. Subgroup sign-sum positivity, character smoothness/Dickman and Burgess analytic bridges, actual squareclass/Smith bridge, Pollack witness application, and concrete local-unit bridges remain unformalized. Local verification: PASS exact Python/SymPy checker (actual `n=9` character span, exact hard `n=49` determinant, three abstract sign controls, five large-degree certificates); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md. First remaining formal goal: formalize subgroup sign sum, squareclass conductor bridge and analytic dependencies. First mathematical goal: find independent proof excluding K_D=1 or force a violated actual cut/height bound for every survivor. The fixed/growing local escape barriers #323/#338/#342/#407 are not defeated; no complete proof.

Replay:
    python3 Yamamura/Research/check_joint_invisible_height.py
    lake exe cache get
    lake env lean Yamamura/Research/JointInvisibleHeight.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.JointInvisibleHeight` now compiles under Lean 4.36 and is kernel-checked: smooth count versus character mass `S.card·c ≤ ∑ mass` for the finite counting input, independent hard certificate dimensions. Registered as graph node `joint-invisible-height-input`. Subgroup sign identity, character positivity, and the analytic/actual bridges remain unformalized.
