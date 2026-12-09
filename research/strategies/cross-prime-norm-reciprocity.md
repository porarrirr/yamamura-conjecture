# Character-filtered cyclotomic isolation across distinct primes

Refs #1 (target/exploration, scope comment 7542497448), #96/#151/#172/#202/#227/#231/#234/#235/#239/#244/#255/#256. Primary role: mathematical research. Read AGENTS.md, main STATUS, literature and failure index, the failure records in #181/#234/#256, and recent PR summaries through #259. The delta combines the individual prime-support restriction in #231 with private-support extraction in #235, but requires only the tame complement, not the full complement. It gives a different-prime witness from factorwise unit signs even when the detector prime is itself locally square. No new total degree coverage or complete proof claimed.

## Concurrent review and narrowed delta

After submission, reviewed concurrently opened #260–#266. #260 independently derives the same conductor-character projection, a stronger cut certificate using the ordinary gcd of the q-free parts (rather than saturation), the same n=3249 exact control, and the rank identity for degree-prime columns. #264 likewise overlaps and credits #260; its high-band exclusions are separate. Credit #260 for these results, not a novelty claim here. The distinct candidate delta is the multi-character **edge-tensor dual** with arbitrary detector primes and dyadic character, filtering actual edge labels by further support restrictions, and the two distinct above-degree odd-valuation witnesses in the same control. #266's geometric capacity can be used as an additional necessary support filter, not a new claim here.

## 1. Filtered private-support theorem

Let n=s^2>1 be an odd square, L=lcm(1,...,n), A=L F_n, R_d=Res(Phi_d,A) for 1<d|n, P=prod R_d. These are positive odd integers, and disc(F_n)=n L^(1-n) P has squareclass [P] (#151). Let q be any odd prime dividing n, m=n/q^v_q(n). Split the tame indices 1<d|m into two blocks D,E and put U=prod_(d in D) R_d, V=prod_(d in E) R_d (empty product 1).

Write U_private=U/gcd(U,V^k) for any k>=bitlength(U); this removes exactly all prime-power parts of U whose prime divides V. Equivalently repeatedly divide by gcd with V until coprime. Define chi_q(T)=( (T/q^v_q(T)) / q ), the Legendre symbol of the q-free integer.

**Theorem.** If disc(F_n) is square over Q then chi_q(U_private)=+1 for every q,D,E as above. If chi_q(U_private)=-1, there exists an odd prime ell != q such that (ell/q)=-1 and v_ell(disc(F_n)) is odd. In particular ell is a witness distinct from q, regardless of the local squareclass at q.

Proof. For ell != q and q|d, write d=ell^a d0 with ell coprime to d0. The residue degree of ell in Q(zeta_d) is ord_(d0)(ell) (ord_1=1), so v_ell(R_d) is an integer multiple of this residue degree, by ideal factorization of the norm. Since q|d0, (ell/q)=-1 implies ord_q(ell) even, hence v_ell(R_d) even. This is the primewise argument underlying #231; it applies to ramified ell as well.

If chi_q(U_private)=-1, its prime factorization supplies ell != q with (ell/q)=-1 and odd valuation in U_private. By construction ell does not divide V, and its valuation in U equals that in U_private. All remaining factors have q|d, so their ell-valuations are even. Thus v_ell(P) is odd; the rational square prefactor changes valuation by an even integer. This contradicts the square hypothesis. Conversely if P is square then every nonresidue ell outside V must have even valuation in U_private, giving chi_q(U_private)=+1. No assumption is made that U or V is locally a unit, or that ell lies in a particular leading band. Saturation is needed if gcd(U,V) has unequal valuation at a shared prime; removing just one gcd would not be sound.

In particular if gcd(U,V)=1, a negative chi_q(U) certifies a global witness without computing any of the norms with q|d. If both chi_q(U) and chi_q(V) are negative and the gcd is 1, there are at least two distinct odd-valuation witness primes, one in each block. This can hold even if chi_q(P)=+1. The ordinary gcd certificate in concurrent #260 is stronger than this saturation version. This is not merely the total-unit projection of #231 or the private-support test against the full complement of #235/#239: wild indices can share ell, but cannot cancel its odd valuation.

## 2. Simultaneous cross-prime signature constraints

Let T be any finite list of distinct odd detector primes (they need not divide n); optionally include the dyadic character. For odd primes ell define a vector lambda(ell) in F_2^T by the bit of (ell/q) if ell!=q and zero if ell=q, and optionally the bit of (2/ell). Define a row u_d by the corresponding unit character bits of the actual R_d (and optionally its dyadic character). Let b_ell be the column vector with entries v_ell(R_d) mod 2. Multiplicativity gives the exact matrix identity

    U = sum_ell b_ell lambda(ell)^t,

where U has rows u_d. If P is square, every b_ell has even Hamming weight; each nonzero such vector can be paired into distinct vertices. For any q|d, a support incidence at d forces lambda_q(ell)=0 (the ell=q convention also gives zero). Therefore under the square assumption each pair (d,e) labelled ell contributes (e_d+e_e) lambda(ell)^t, where lambda has zero coordinates at any detector prime dividing either d or e. The support restrictions of #255, #254 etc. can additionally filter these triples.

Consequences:
- U must lie in the F_2 span of the allowed edge tensors, for any rigorously justified over-approximation of possible triples. If vertex test vectors t_d satisfy (t_d+t_e) dot lambda(ell)=0 for every allowed triple, then sum_d t_d dot u_d=0. A nonzero value contradicts the global square hypothesis. This is a multi-character cut criterion, reducing to the dyadic component criterion of #255 with one character. Using a span is a relaxation (it need not enforce all simultaneous capacities or actual prime multiplicities).
- rank(U) is a lower bound on the number of distinct primes having nonzero b_ell and nonzero lambda(ell), by the rank-one expansion. Under the square hypothesis these must all be collision primes.
- In particular an abstract assignment using only primes ell=1 mod n cannot represent a nonzero actual signature column at any q|n. This does not contradict #255, whose abstract model explicitly did not represent the actual harmonic norm residues. It adds actual arithmetic information omitted by that model, rather than disproving feasibility of all more general assignments.

The dual criterion is strictly stronger than testing each character column against its own allowed-edge graph, at the level of a linear relaxation. For example, take three vertices a,b,c, two character coordinates, and only two possible edge tensors: (a,b) with label (1,1), and (b,c) with label (1,1). The desired rows (1,0), (1,1), (0,1) are feasible in each column separately, and both columns have even total parity; but all allowed tensors have equal columns, so the joint matrix is impossible. Explicit dual: t_a=(1,1), t_b=t_c=(0,0). Every allowed edge has zero pairing, while the desired matrix pairs to 1. This is an abstract illustration of strictness, not a model of actual norms or a new degree certificate. The joint constraints use the same edge labels in all coordinates, unlike separate component tests.

The filtered private-support theorem in section 1 supplies an effective way to eliminate all cross-block edges in one such character without computing the wild complement. Neither theorem guarantees a negative cut or a private negative character for all degrees.

## 3. Actual hard-quarter control: n=3249, q=19

Take n=57^2=9*19^2=3249. It is in [3072,3584), the third dyadic quarter of [2048,4096). The only nonidentity tame conductors at q=19 are 3,9. Exact integer arithmetic (fold A coefficients modulo X^d-1 and compute the multiplication determinant in Z[X]/Phi_d) gives:

| d | bitlength R_d | R_d mod 8 | R_d mod 19 | chi_19(R_d) |
|---|---:|---:|---:|---:|
|3|9290|5|15|-1|
|9|27872|5|3|-1|

gcd(R_3,R_9)=1 and gcd(R_3,L)=gcd(R_9,L)=1, checked exactly by Euclid, not by limited prime search. Hence section 1 yields at least two distinct odd-valuation primes ell !=19, each a nonresidue modulo 19 and strictly greater than n (since neither divides L), certifying the actual discriminant nonsquare. No full norm or prime factorization is required. An exploratory search of primes <10^6 (SymPy primerange, not included in the checker and not needed for the proof) found no such nonresidue odd-valuation prime in either factor; the certificate is existential, not an explicit prime.

Moreover q=19 is genuinely locally square: leading digit m=9, H_9(1)=13 mod19, Res(Phi_3,H_9)=15 and Res(Phi_9,H_9)=3 mod19. A mod19 is a nonzero scalar times H_9^(19^2); all three resultants including the identity are nonzero. For d=19^a e with e|9, reduction Phi_d=Phi_e^phi(19^a), so all wild factors are 19-adic units. Their individual unit characters are +1 by #231. The two tame negative characters multiply to +1, hence P and disc(F_n) are squares in Q_19. Thus the new filtered criterion detects an actual cross-prime contradiction even where the complete local square test at the detector prime gives no witness. It rules out the split-only model for this actual n by the negative individual signs, then rules out every other possible cancellation by the exact tame gcd. The degree itself is already covered by prior certificates (#250); no new degree coverage is claimed.

## 4. Scope and handoff

For n a prime power there is no nontrivial tame block, and for general n the private character can be positive or shared support can persist. The general obligation remains to prove that some filtered cut or another independent certificate is nonzero for each hard-quarter odd square, including prime squares and 3 not dividing s. The global local-to-square equivalence or Hilbert reciprocity alone does not force such a cut. #256's genuine odd/odd local cancellation at 19 is not excluded by this theorem; in that example 19 does not divide n and the theorem does not apply with q=19. No universal support-isolation claim is made.

Exact standalone Python 3.13.5 replay of the checker PASS: integer determinants, gcd, leading-band residues, two factor signs, hard-quarter bounds. Lean 4.36.0 now contains `Yamamura.Research.CrossPrimeNormReciprocity`: kernel-reduced exact hard-quarter parameters for `n=3249`, negative Euler certificates of the two displayed 19-unit residues, bit-count arithmetic, and replay dimensions. The residue-degree norm filtration, saturation lemma, character multiplicativity, joint edge-tensor rank bound, exact resultant determinants, and gcd filtration remain unformalized. Local verification: PASS exact Python/SymPy checker (tame norms coprime to `L` and each other, two negative 19-unit characters, strict joint-cut example); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: the cyclotomic residue-degree divisibility for odd valuations (reuse #231), then saturation lemma and prime-factor character multiplicativity. Next commands:
    python3 Yamamura/Research/check_cross_prime_norm_reciprocity.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No Target, Result, proof graph, active route, verifier or toolchain changes. Candidate prose argument, pending independent review.
