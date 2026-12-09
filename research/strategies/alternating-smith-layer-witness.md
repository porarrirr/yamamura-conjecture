# Alternating invariant factors, exact odd-layer compression and a large-witness size dichotomy

Refs #1 (target, exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550072587), #202/#248/#283/#354/#368/#372/#378/#384/#387/#388/#391/#392/#396/#397, #373/#386/#395. Primary role: mathematical research. Credit #397 for the Smith Gram/cut energy and its mod-4 identity, #373 for the DVR Smith layer formula, #396 for the closed wild depth formula, #391 for tame filtrations, #234 for the gcd-free squareclass approach. The new delta is an exact alternating invariant-factor integer which divides BOTH the global exponent and the #397 energy, with fourth-power quotient in the latter, and its connection to a uniform actual-character size dichotomy. This is not a new fixed-prime formula or a proof of universal witness existence.

## 1. Actual global integer

Fix odd square n=s^2>1, L=lcm(1,...,n), A=L F_n, and D={d>1:d|n}. For nonempty B subset D let C_B be the direct sum of the actual C_d=Z[X]/(Phi_d,A). Since A mod 2 is a monomial with unit coefficient and Phi_d(0)=1, all C_d are finite with odd order. Their orders R_d are positive, since the complex primitive roots occur in conjugate pairs. Differentiation gives F_n'=G_n=(X^n-1)/(X-1), and the resultant-discriminant identity gives disc(F_n)=n*prod_D R_d/L^(n-1) (the sign is positive since n=1 mod 8). Thus its rational squareclass is the squareclass of |C_D|.

Write the invariant factors of C_B in descending divisibility order a_1,...,a_t (a_(i+1)|a_i). Pad by a trailing 1 if necessary. Define

    J_B = prod_i (a_(2i-1)/a_(2i)).
    Q_B = prod_i a_(2i).

Every quotient is integral and |C_B| = J_B Q_B^2. Moreover J_B divides a_1=exp(C_B) (if the group is trivial use exponent 1), since a_1/J_B is the product of a_2/a_3, a_4/a_5,...,a_t. The exponent is the lcm of the conductor exponents, and each conductor exponent is the least positive integer in (Phi_d,A) intersect Z. Thus J_B is a global actual integer, not an abstract replacement of the norms.

For p prime, let b_d(j) be the Smith layer dimension of C_d, and b_B(j)=sum_d b_d(j). Write lambda_i=v_p(a_i). Counting the boxes of the partition lambda gives

    v_p(J_B) = sum_i (-1)^(i-1) lambda_i
             = sum_{j>=1} (b_B(j) mod 2) = o_B(p).

Indeed each layer j contains the first b_B(j) indices, whose alternating sum is 0 or 1. This is the *exact* count that #397 only obtains as a lower bound/congruence for its cut energy E_B. For every cut S in B, let u_j=sum_{d in S}b_d(j)-sum_{d notin S}b_d(j). Then u_j^2 >= b_B(j) mod 2 and u_j^2 = (b_B(j) mod 2) mod 4. Consequently

    J_B | E_B, and E_B/J_B is an integer fourth power.

This follows even if different primes choose different maximum cuts, by taking minimum over cuts separately at each prime. The divisibility may be strict for actual norms, not just artificial rows (Section 4). In particular a single integral Smith computation of the block diagonal actual multiplication matrices, or a merge of their invariant factors, removes the need for the exponential complementary-cut enumeration of #397. This is a mathematical comparison, not a claim of practical polynomial-time bit complexity for enormous n.

For any partition B=B_1 disjoint ... disjoint B_k, J_B divides prod_i J_(B_i) with square quotient. In fact its p-valuation difference is exactly 2 sum_j floor((sum_i (b_(B_i)(j) mod2))/2). Unlike a maximum-cut energy, these cancellations are layerwise and explicit.

## 2. Link to the full local formulas

At odd p, use notation of #396: a=v_p(n), r=n/p^a, e=floor(log_p n) (e=0 if p>n), and A_p=p^e F_n. A/A_p is a p-unit. At a tame orbit O of degree f_O, write c_O=v_p(A_p(z)); for nonidentity orbits the tame contribution to b_D(l) mod2 is f_O [l<=c_O]. The identity is absent from tame D.

For primitive wild layer j=1,...,a the ramification index is phi=(p-1)p^(j-1). In the shallow case of #396 the normalized integral DVR length is k=phi*c_O; in the deep case it is k=phi*T_j+lambda(O)*p^(j-1). Over an orbit with residue degree f_O the layer dimension is f_O min(phi,max(0,k-phi*(l-1))) by the p-adic DVR filtration (#373). The even full layers vanish mod2, leaving only the deep fractional last layer. Hence

    b_D(l) mod2 =
      sum_{O nonidentity} f_O [l<=c_O]
      + sum_{O including identity,j} f_O lambda(O)
             [c_O>T_j(O)] [l=T_j(O)+1]  mod2.

The depth thresholds are e+a-2j+2 for nonidentity and e+a-2j+1 for identity. The formula uses #396's lambda 1,2,3 and no shallow restriction. Sum the *bits*, not the raw integers, over l to recover v_p(J_D), rather than merely the determinant parity. At p>n a=e=0, so no wild sum is present; the original actual harmonic polynomial is used. At p=2 all valuations are zero as above. The normalized unit character of J_D agrees with that of disc(F_n) at every p since their quotient is a rational square. For p<=n, #391/#396's all-depth tame/wild tests can therefore be used without computing J_D itself. This paragraph is a composition of paper results, not a kernel-checked local-field bridge.

## 3. Pointwise large-prime size dichotomy (unconditional)

Let J=J_D and K=sf(J) the positive squarefree kernel. The following theorem holds for any fixed prescribed n, not a density statement in n. If disc(F_n) is locally square for every prime p<=n then:

* K=1, or K >= (n+1)^2.
* More strongly, for every fixed 0<delta<4 sqrt(exp(1))-4 there is n_0(delta) such that, for n>=n_0(delta), K=1 or K>n^(4 sqrt(exp(1))-delta).

The second assertion uses the classical unconditional Burgess bound for primitive characters of cubefree conductor, not GRH. Since K|J|exp(C_D), these are bounds on an exact actual compressed integer. If J_> = J / prod_(p<=n) p^v_p(J), then in the no-small-witness case the removed factor is a square, K|J_>, and all prime factors of J_> exceed n. In particular J_> cannot lie strictly between 1 and (n+1)^2. More generally for n>=n_0(delta), any nonsquare J_> <= n^(4 sqrt(exp(1))-delta) contradicts absence of small witnesses. One can equivalently conclude: if J is nonsquare and J (or exp(C_D)) is at most this bound, a witness p<=n exists. This does not assume a witness in Band 2 or any fixed band.

Elementary proof of the first bound: local squareness gives no prime factors of K <=n and K=1 mod8. If 1<K<(n+1)^2 then K must be prime. Put h=floor(sqrt(K))<=n. All integers 1,...,h are quadratic residues mod K by reciprocity, as is -1. For any nonresidue a, the h+1 distinct residues 0,a,...,ha on the circle of length K have a circular gap of positive integer size <=floor(K/(h+1))<=h. This gap is congruent to a*b or -a*b with 1<=b<=h, contradiction. Thus a nonsquare K of that size has a small prime witness.

Proof of the stronger asymptotic bound: suppose 1<K<=n^c, c=4 sqrt(exp(1))-delta. The quadratic character chi=(K/.) is nonprincipal primitive of conductor K (K squarefree, K=1 mod8). For all primes <=n it equals 1, hence it equals 1 on every n-smooth integer. Choose fixed u with max(1,c/4)<u<sqrt(exp(1)); let x=floor(n^u). Since x<n^2, each non-n-smooth integer <=x contains exactly one prime >n, to exponent one. By the prime reciprocal Mertens theorem and pi(x)=o(x),

    # {n-smooth k<=x} = x - sum_(n<p<=x) floor(x/p)
                      = x (1-log u+o(1)).

The character sum through x is at least 2 times this count minus x, hence at least x(1-2 log u+o(1)), a fixed positive fraction. This remains true when some primes >n divide K (character zeros cause no difficulty). Burgess gives for integer R>=2 and any eps>0

    |sum_(k<=x) chi(k)| <<_(R,eps) x^(1-1/R) K^((R+1)/(4R^2)+eps).

Choose R large enough that u>c(R+1)/(4R), then eps small enough that -u/R+c(R+1)/(4R^2)+c eps<0. The right side is o(x), uniformly for K<=n^c, contradiction. All uniformity is in the cubefree conductor bound and fixed u,R,eps; the prime reciprocal sum uses no degree-dependent progression. The classical Burgess estimate is stated, for example, at https://arxiv.org/abs/2511.17778 (abstract). This is the usual smooth-number argument adapted to the *actual* discriminant character after #396, rather than to the huge auxiliary Band-2 character.

## 4. Exact controls and remaining obstruction

Independent local Python 3.13.5/SymPy 1.14.0: 8,000 synthetic three-column profiles; four actual rows using independent exact integer resultants and mod-p gcd (when valuation equals nullity all nonzero invariant exponents are 1); 5,061 squarefree character controls K=1 mod8 up to 50,000. All passed. Strict actual example hard n=25, p=31>n: conductor 5 has Smith profile (2), conductor 25 zero. Thus v_31(J_D)=0 but v_31(E_D)=4, removing 31^4 exactly. At n=225,p=3 the profiles at d=3,9 are (2),(6), all others zero: J exponent zero and E exponent 16. These are actual strict improvements, not new solved degrees. The tests do not prove Burgess or the wild-layer bridge; no full enormous J was computed. An attempt at complete integer Smith normal forms across n=25,49,81 exceeded the local 20s command budget; the exact local row checks replace it.

The new size dichotomy rules out every nontrivial compressed residual below the indicated threshold under all-small-local-squares, but **does not** prove J nonsquare, J_>!=1, or an upper bound of that order for all residual n. An actual square J, or a nonsquare kernel larger than the threshold, has not been excluded. #323/#338/#342 escape mechanisms remain; #248's huge auxiliary-conductor obstruction is not bypassed unless an actual size estimate is proved. No new degree beyond prior coverage asserted. First mathematical gap: establish a uniform nonsquare/size result for J_D or force a large odd prime factor, exploiting the actual harmonic matrices, not an arbitrary Smith profile.

Lean 4.36.0 now compiles `Yamamura.Research.AlternatingSmithLayers`: kernel-checked finite pairing factorization, layer-pair parity arithmetic, exact hard compression dimensions, and replay dimensions. Alternating invariant factors, finite-abelian-group layers, actual resultant/module bridge, character kernel estimates, cubefree Burgess bounds, smooth-number arguments, and concrete valuation transfer remain unformalized. Local verification: PASS exact Python/SymPy checker (8000 synthetic profiles, four actual rows including hard `n=25,p=31` compression and `n=225,p=3`, 5061 elementary character bounds); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md. No fixed Target, Result, route, graph, STATUS, verifier or workflow edits. First formal goal: compile the elementary module, then connect alternating invariant factors to the finite abelian group layer dimensions and the actual resultant. Reproduce:

    python3 Yamamura/Research/check_alternating_smith_layers.py
    lake exe cache get
    lake env lean Yamamura/Research/AlternatingSmithLayers.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Concurrent review through #403

#402 and #403 independently derive the same alternating Smith invariant-factor compression, fourth-power comparison and local connection, including the same n=25,p=31 strict control. Credit both; Sections 1–2 are independent corroboration, not a priority claim. The distinct contribution of this PR is Section 3's pointwise unconditional size dichotomy for the actual compressed discriminant character (Burgess plus smooth-number count, and elementary quadratic threshold), and its independent checks. #398 is a fixed-prime harmonic density result, #399 a bounded kernel-checked extension, #400 a fixed band, #401 a highest-band unit obstruction; none discharges the universal selection obligation. No new degree coverage is asserted.

## Lean verification status

`Yamamura.Research.AlternatingSmithLayers` now compiles under Lean 4.36 and is kernel-checked: the pairing identity `actual = representative · evenProduct²` (squareclass extraction) and exact layerwise cancellation `layerPair` (mod-2 count of the (b,j≤a) interval). Registered as graph node `alternating-smith-layers-input`. The finite abelian group bridge and local/global connections remain unformalized.
