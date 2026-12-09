# Independent near-half offset characters in the square-root parameter

Role: mathematical research; #1, target/exploration. Complements #68 (short-offset criterion and primality obstruction), #49/#151 (second-band criterion) and #142 (bounded offset obstruction). No Target, graph or route changes.

## Exact character theorem

Let r>=5 be prime, r=1 mod 4, k=r-2, C_r=(2^r+1)/3, d_r the positive squarefree part of C_r, R_r=rad(C_r). For odd s with s²>3k, put p=(s²-k)/2. If p>3 is prime, then p belongs to the second band s²/3<p<s²/2. The #68 normalized unit discriminant criterion is chi=(3(2^r+1)/p). It follows directly by reducing p F_n to X^p(1+X^p/2) at the nontrivial nth roots, n=s², and applying 2^n=2^r mod p. When chi=-1 the discriminant is nonsquare; when chi=+1 it is a square in Q_p (not necessarily in Q); chi=0 is inconclusive.

The following full character, including the singular case, is an explicit periodic function on odd s:

    chi_r(s) = 0 if gcd(s²-k,R_r)>1,
             = epsilon_r Jacobi(s²-k,d_r) otherwise,
    epsilon_r = +1 if r=5 mod 8, -1 if r=1 mod 8.

Proof: C_r=3 mod 8, hence d_r=3 mod 8 (odd squares are 1 mod 8). Also 2^r+1=3r mod 9 by binomial expansion, so 3 does not divide C_r. Every prime q dividing C_r therefore has ord_q(2)=2r: the order divides 2r but not r, and order 2 would give q=3. In particular q>=2r+1>k. For different primes r these full prime supports are disjoint, including even-valuation factors. The case p|C_r is exactly gcd(s²-k,R_r)>1 for prime p only if a q|C_r divides s²-k=2p, since all such q are odd. In the nonsingular case 3(2^r+1)=9 C_r has squareclass d_r, and quadratic reciprocity gives
    (d_r/p)=(-1)^((p-1)/2) (p/d_r)
           =-(-1)^((p-1)/2) (s²-k/d_r).
Here (2/d_r)=-1. Because s²=1 mod 8, p=(3-r)/2 mod 4; the parity factor is exactly epsilon_r. The odd-square assumption alone does NOT force p=3 mod 4; that incorrect intermediate assertion was caught by replay and corrected. Using only d_r in the singular test would also lose even-valuation factors; R_r is required.

## Exact residue counts and independent signs

For each q|R_r put z_q=1+(k/q), N_q=q-z_q. The elementary identity
    sum_{x mod q} ( (x²-k)/q ) = -1
holds because pairs (x,y) with x²-y²=k are in bijection with a=x-y nonzero by x=(a+k/a)/2, y=(k/a-a)/2. Thus the counts of positive and negative signs are (N_q-1)/2 and (N_q+1)/2, respectively. This applies because q>k>0.

CRT gives exactly T_r=prod_{q|R_r} N_q nonsingular residue classes modulo R_r. Their signed sum is epsilon_r*(-1)^omega(d_r)*prod_{q|R_r, q∤d_r} N_q. Consequently conditional on nonsingularity, the exact fraction of sign sigma is
    (1+sigma*epsilon_r*(-1)^omega(d_r)/prod_{q|d_r} N_q)/2.
Its difference from 1/2 is at most 1/(2(2r-1)), since d_r>1 and N_q>=q-2>=2r-1. Even valuation factors only affect the nonsingular count. For distinct r, the supports R_r are coprime, so the complete three-valued sign variables on odd residue classes modulo 2 prod R_r are independent, unconditionally and conditional on all being nonsingular. Each joint sign pattern therefore has positive explicit density among odd s, and occurs in every sufficiently large hard-quarter root interval [sqrt(3/2)*2^a,sqrt(7/4)*2^a). This is a residue-density result, NOT a density of primes p.

## Joint local admissibility and conditional prime result

For every J>=1, choose distinct primes r_i>4J+3 with r_i=1 mod 4L, L the product of odd primes <=2J+1; Dirichlet supplies such primes. Set k_i=r_i-2, R_i=R_{r_i}. Given any desired signs sigma_i in {-1,+1}, construct a reduced CRT class a mod M, M=2L prod R_i, on which all signs hold and all J candidate polynomials avoid every prime divisor of M.

At each odd ell|L choose s=1 mod ell: k_i=-1 mod ell and s²-k_i=2 mod ell. At each q|R_i, choose a prescribed sign for (s²-k_i)/q if q|d_i, with product epsilon_i sigma_i over such q; at the remaining q impose only nonvanishing. Each sign has at least (q-3)/2 representatives before excluding s=0 and the other J-1 polynomials' roots. These exclusions remove at most 2(J-1)+1; q>=2r_i+1 makes a representative available. Choose s odd at 2; all p_i=(s²-k_i)/2 are odd. CRT gives a with gcd(a,M)=1 and gcd(p_i(a),M)=1.

In the progression s=a+Mt the J+1 integer polynomials s and ((a+Mt)²-k_i)/2 are irreducible over Q (k_i=3 mod 4 cannot be a rational square), have positive leading coefficients, and have no fixed prime divisor of their product: primes dividing M were handled above; for any other prime ell>2J+1 at most 2J+1 residues of s are prohibited and M is invertible. Thus Schinzel's hypothesis H, *if assumed*, gives infinitely many prime s for which all p_i are simultaneously prime and have the prescribed actual signs. For all-negative signs this produces simultaneous witnesses; for all-positive signs it yields an obstruction to these particular witnesses even with all candidates prime. No appeal to H is required for the residue result; Dirichlet also yields infinitely many prime roots in the CRT class, but does not ensure the quadratic candidates are prime. The conditional H assertion does not imply a pointwise solution and does not assert the simultaneous primes land in the hard quarter.

The same admissibility argument applies to the particular r tuple (13,17,29,37): at ell=3,5,7 respectively take s=1,2,3 (s²=2 mod 7 can instead use 3), avoiding all four roots; the checker actually selects the first available residue. For q|R_i the same counting inequality works. 

## Finite controls and hard-quarter obstruction

Python 3.13.5, SymPy 1.14.0, local exact replay:
    python3 Yamamura/Research/check_near_half_offset_characters.py
48,459 residue evaluations, 1,434 direct prime-character comparisons, all 16 sign patterns for the four offsets k=11,15,27,35 via CRT and local admissibility controls through q<1000. Prime-root scan from 3 through 1,346,243 (stopped after first qualifying hard-quarter all-positive example at or above 1,000,000): 14 of 16 patterns realized with all four candidate values prime. In particular s=1346243, n=1812370215049, Q=2^40; 3Q/2<=n<7Q/4. The four primes are 906185107519, 906185107517, 906185107511, 906185107507. All four characters are +1, so all four normalized discriminant units are squares at these primes. This is NOT a counterexample to Yamamura and does not exclude other primes. The all-negative example is s=923227. All tested integers requiring primality are below 2^64; SymPy's deterministic range applies. Wall time 5.81s, peak RSS 129888 KiB. Local file replay PASS; fresh Git checkout not available (DNS failure). The initial sign identity failed before correcting epsilon_r; rerun passed.

## Remaining obstacle and handoff

No universal witness existence: root-residue independence does not control primality at a fixed s. A fixed finite selection cannot suffice, both because #68/#142 show prime gaps and because all-positive sign patterns are locally admissible. The next direct attack is a quantitative joint prime/character estimate as offsets grow with s, or another band/global norm argument. A proof must not interchange the quantifiers over s and primes.

Lean candidate NearHalfOffsetCharacter.lean isolates the finite-field pair bijection. First goal: compile that equivalence, then derive cardinality/sign counts, formalize quadratic reciprocity and order-support disjointness, and connect to #151/#68. Schinzel H is a separate unproved assumption, not imported into the target. Lean/lake/elan absent; cache, repository tests and verifier NOT RUN. Next commands:
    lake exe cache get
    lake env lean Yamamura/Research/NearHalfOffsetCharacter.lean
    python3 Yamamura/Research/check_near_half_offset_characters.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
