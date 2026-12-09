# Prime-row clique and capacity constrained joint-character sumsets

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549356762), #253/#254/#315/#323/#338/#340/#341/#342/#348/#365/#367/#373/#376/#386. Primary role: mathematical research. Base 00c744462ecc6345bdaab4d24841d3acf07b9029. Latest metadata reviewed through #391. Credit concurrent #376 for the linear joint-character edge span and dual; this note deliberately strengthens it by keeping each prime's row indivisible. No complete proof or new degree coverage claimed.

## 1. Actual norms and finite prime universe

Fix odd n=s², A=lcm(1,...,n) F_n, R_d=Res(Phi_d,A)>0 for nontrivial divisor conductors d in D. These are the actual integer norms, not auxiliary seeds. Let M_{p,d}=v_p(R_d) mod 2. Write T_dc for the positive finite synchronized tensor index of #365. The integral common-zero containment in #373 shows every common prime of R_d,R_c divides T_dc, including ramified primes. Thus under P_n=prod R_d square, the support of every odd row belongs to the finite set P of primes dividing at least one T_dc: each nonempty row has even cardinality and hence at least two entries. Additional sound pair-index restrictions from #341/#357/#367/#373/#386 may shrink the allowed edges. No assumption that every eligible prime or pair actually occurs.

At each p in P construct a graph E_p whose edges contain every pair of distinct odd actual columns. For example retain only pairs with p|T_dc and v_p(T_dc)>=e_d e_c f_d f_c by #373, with f_d=ord_{d/p^v_p(d)}(p) (order at 1 is 1), e_d=phi(p^v_p(d)). Restrict vertices to odd f_d since a norm valuation is f_d times an integral sum of local valuations. Optional known local odd/even entries can be imposed separately. Under the square hypothesis the support J_p of each actual row is an EVEN CLIQUE of E_p, not merely a union of matched edges. This distinction is important: all pairs of odd entries are simultaneous common-prime collisions.

## 2. Capacity constraints of arbitrary arity

For p>n define b_d=ord_rad(d)(p), f_d=ord_d(p), J_d=d/gcd(d,p^b_d-1). For every L|n, #254 equation (3) yields
    (L+1) sum_{d in J_p, L|J_d} f_d <= n.
Indeed each odd column has at least one singular orbit of degree f_d. For p<=n the same #254 small-prime capacity applies to tame columns with positive leading digit m, using L(floor(m/L)-1) as the bound (zero when m<L). Other sound simultaneous inequalities can be imposed without changing the argument. The #373 layer bounds can also exclude pairs at ramified primes without discarding the row. Let F_p consist of the even cliques satisfying all selected capacities and known local constraints. The empty row is included unless known odd entries rule it out.

The large-prime inequality is a mathematical result of #254, not a new proof of it. Recall why it applies: over F_p, for L|J_d an entire L-root fibre of every singular orbit is singular. Its projected orbit has f_d/L distinct roots, disjoint across orders/orbits. The grouped harmonic coefficient rows force each projected root to have multiplicity L+1 in one polynomial of degree n/L (the Euler differential identity including the constant row). Counting yields the stated inequality. This is a bound for actual A, not a random-polynomial model.

## 3. Global sumset obstruction

Choose any finite list of homomorphisms chi_i: Q_{>0}^*/squares -> F2, including normalized p-adic unit characters, valuation parity, or quadratic residue characters on units extended by assigning a value at the uniformizer. Define b_{di}=chi_i(R_d), lambda_p=(chi_i(p))_i. For S subset D write u_p(S)=1_S tensor lambda_p, an element of V=F2^(D x k). Under P_n square,
    b in SUM_{p in P} {u_p(S): S in F_p}.                 (1)
Proof: every actual odd support is one member of F_p; multiplicativity of characters and unique prime factorization imply b=sum_p u_p(J_p). The empty outside-P rows contribute zero. This works for arbitrary exponents and ramification, and does not presume a private prime. Conversely failure of (1) proves P_n nonsquare, thus M_n*1!=0. Membership is not sufficient for actual cancellation: this is an exact characterization of the relaxed finite row-choice problem only.

Compute (1) recursively, starting with Q_0={0}, then Q_{j+1}=Q_j+{u_p(S): S in F_p}, retaining binary vectors only once. A sound projection to fewer character coordinates may be used. The linear span in #376 contains this sumset since every even clique splits into pairs. But that span allows a prime to be used repeatedly and forgets higher-arity constraints. Even for a complete graph on four vertices with one prime and lambda=1, capacity two allows only the zero row and six two-entry rows. The vector 1111 belongs to the edge span (two disjoint edges) but not the sumset. This strict example is abstract, not a model of actual harmonic norms.

A cheaper sufficient obstruction uses nonnegative weights w_{di} on the marked coordinates b_{di}=1. Any candidate sum representing b must hit each marked coordinate at least once, so
    sum_{b_di=1} w_di <= sum_{p in P} max_{S in F_p}
       sum_{d in S, i: b_di=1, chi_i(p)=1} w_di.           (2)
If an F_p is empty, the square hypothesis already fails. Otherwise a violation of (2) proves nonsquareness without enumerating the full sumset. This is a nonnegative weighted covering relaxation, not a necessary-and-sufficient dual. In the abstract example all weights 1 give 4<=2, impossible, although every linear dual accepts.

## 4. Strict actual-conductor arithmetic capacity example

Take s=1341=9*149, n=1798281 in the third dyadic quarter (k=20), p=1798309 prime > n. Four conductors
    d=22201, 66603, 199809, 599427
divide n. Exact modular order arithmetic gives (b_d,J_d,f_d)=(37,149,5513) in each case. Set L=149. Each column has capacity cost 150*5513=826950. Any pair passes the #254 bound since 1653900<=1798281, but any triple fails since 2480850>1798281. Therefore at most two of these four actual norms can be divisible by p, irrespective of all other conductors. The complete pairwise arithmetic capacity graph on these four alone admits the four-entry even vector, which the actual joint capacity forbids. This does NOT assert that any individual norm is divisible by p, that the synchronized index retains all six edges, or that this degree is newly solved. It isolates a genuine arithmetic distinction between pairwise capacity constraints and simultaneous feasibility.

## 5. All-even case and remaining proof obligation

If every actual column has only even valuations then b=0 for every character and empty rows are feasible (unless independent local data contradicts them). In particular the new theorem alone cannot exclude the all-even case. For 3|s in the hard quarter, #235 already gives R_3=5 mod 8, excluding all-even in that subfamily; otherwise an independent nonzero signature or odd valuation is needed. Even a nonzero signature need not be excluded by (1). Neutral inflation #323/#338 and growing local escape #342 remain barriers, and #348 does not guarantee enough arbitrary-column characters. The remaining universal obligation is to exhibit, for each hard composite square, a failed row-sumset certificate or another actual odd total valuation; in the all-even branch prove at least one actual nonsquare factor first (or directly find a witness). No unconditional pointwise coverage claim, no changes to Target/Result/graph/route/STATUS/workflow.

## Verification

Standalone Python 3.13/SymPy exact replay passed 320 graph/budget cases, direct sumset equality, inclusion in edge span, marked-coordinate coverage inequalities, abstract strict span example, and the four actual conductor order/quarter/capacity arithmetic checks. No full norm or synchronized index computed at n=1798281. Lean 4.36.0 now compiles `Yamamura.Research.PrimeRowCliqueCharacterSumset`: kernel-checked finite row-sumset reachability, numeric capacity lemma, exact hard simultaneous-capacity dimensions, and replay dimensions. Actual cyclotomic row support, prime-specific character sumsets, collision cliques, #254/#373 support bridges, and synchronized tensor indices remain unformalized. Local verification: PASS exact Python/SymPy checker (320 graph/budget cases, strict abstract span example, actual hard `n=1798281,p=1798309` capacity control); the checker was made compatible with Python 3.9 by replacing `int.bit_count`; PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First remaining formal goal: formalize the actual row support and #254/#373 bridges.

Replay:
    python3 Yamamura/Research/check_prime_row_clique_character_sumset.py
    lake exe cache get
    lake env lean Yamamura/Research/PrimeRowCliqueCharacterSumset.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.PrimeRowCliqueCharacterSumset` now compiles under Lean 4.36 and is kernel-checked: the Minkowski sumset membership necessity `sum_mem_reach` (any feasible row choice belongs to the reach set) and the hard n=1798281 capacity bounds (at most two divisible). Registered as graph node `prime-row-clique-input`. The actual norm character and capacity support bridges remain unformalized.
