# All-band neutral mixed-conductor blocks and reverse unramified witness transfer

Refs #1 (target/exploration), scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544850503, #151/#202/#231/#234/#235/#238/#239/#247/#253–#256/#283/#284/#289–#293/#294/#296/#297/#300/#302/#306. Primary role: mathematical research. Concurrent metadata reviewed through #316: #313 concerns ramified towers, #315 support/cut rank and fixed-base families; the delta here is a root-permutation block identity in *every* positive leading band, including singular old factors, and its reverse-transfer and factor-pattern obstruction. No universal selection claim.

## 1. Exact mixed block formula

Let p be an odd prime, n=N_0 M an odd square, N_0 an odd square, M=t^2 with t odd, gcd(N_0,t)=1 and p not dividing t. The prime p may divide N_0. Write e=floor(log_p n)>=1, m=floor(n/p^e), so 1<=m<p, L=lcm(1,...,n), A=L F_n, h=h_m=sum_{i=1}^m X^i/i in F_p[X], and a=L/p^e mod p (a nonzero element). Use the actual positive integer norms R_j(n)=Res(Phi_j,A) for j>1 dividing n, as in #306. Rational norms differ by a square. For d|N_0, including d=1, define the mixed block

    C_d = product_{c|M,c>1} R_(dc)(n),
    B_d(X) = product_{c|M,c>1} Phi_(dc)(X).

Assume that alpha -> alpha^M permutes the nonzero roots of h in an algebraic closure of F_p, including their multiplicities. This is true, for example, when M is congruent to a power of p modulo the least common multiple of their orders. No cyclic-2-group or prime-order hypothesis is imposed. Put P=Phi_d mod p and

    K_d = sum_{h(alpha)=0, alpha!=0} mult_h(alpha) mult_P(alpha).

Then the following exact congruence holds:

    C_d = (a/m)^(phi(d)(M-1)) M^K_d (mod p).                  (1)

In particular every C_d is a p-unit and a square modulo p, even if the old factor R_d(n) is singular modulo p. This is a statement about the actual mixed norm factors, not about private valuations of auxiliary cyclotomic integers.

**Proof.** Coprimality of d and M gives Phi_d(X^M)=Phi_d(X) B_d(X): the roots on the left in characteristic zero have orders dc, c|M, each once. The identity reduces over F_p even if p|d and P is inseparable. Put b=deg B_d=phi(d)(M-1), an even integer.

For a nonzero root alpha of h put beta=alpha^M, k(alpha)=mult_P(alpha), and let c(alpha) be the nonzero coefficient of (X-alpha)^k(alpha) in the Taylor expansion of P at alpha (if k=0, c(alpha)=P(alpha)). Because p does not divide M, the map X -> X^M has nonzero derivative at alpha. The polynomial identity implies k(beta)>=k(alpha). Since the map permutes the finite root set, these inequalities are equalities on every cycle. Dividing the two local expansions gives the nonzero value

    B_d(alpha) = c(beta)/c(alpha) * (M alpha^(M-1))^k(alpha).

This includes all singular evaluations, so division by P(alpha)=0 is not performed. At zero B_d(0)=1. Multiply over the roots with their h-multiplicities. The c(beta)/c(alpha) terms cancel under the permutation, and the remaining alpha-power terms cancel because the weights w(alpha)=mult_h(alpha)*k(alpha) are permutation invariant:

    product alpha^((M-1)w(alpha))
      = product beta^w(alpha) / product alpha^w(alpha) = 1.

Consequently product B_d(alpha)^mult_h(alpha)=M^K_d. The leading coefficient of h is 1/m; b is even, so resultant symmetry yields Res(B_d,h)=(1/m)^b M^K_d. Since e>=1, p^e F_n reduces to h(X)^(p^e) (exact denominator-normalized leading band). By multiplicativity and scaling of resultants, C_d=Res(B_d,A) reduces to a^b Res(B_d,h)^(p^e). Frobenius fixes F_p, proving (1). Since b is even and M=t^2 is a p-unit square, the claimed conclusion follows. QED.

The singular correction M^K_d cannot simply be omitted: K_d may be positive and includes multiplicities of both h and P. For example p=11, h=(X-3)^2(X-4)^2, M=9, d=55 gives a nonidentity transposition of roots and K_d=40. This is a synthetic algebraic control; the harmonic actual controls are separate.

## 2. Exact descent and witness persistence

Every divisor of n factors uniquely as dc with d|N_0,c|M. Thus all newly added factors, including pure new factors (d=1), form the disjoint blocks C_d. Equation (1) gives, in Q_p^*/Q_p^*2,

    [P_n]=[product_{d|N_0,d>1} R_d(n)].

This first assertion holds even if an old factor is singular. It compares the old conductors evaluated at the NEW degree, not old integer values at N_0.

Suppose additionally e0=floor(log_p N_0)>=1, floor(N_0/p^e0)=m, and Res(G_(N_0),h_m)!=0 in F_p, where G_j=(X^j-1)/(X-1). Then every old conductor is a p-unit at both degrees and its character is the same at both degrees: apply the same leading-band reduction with the appropriate L and e; scaling by a unit to the even power phi(d) has trivial character. Consequently

    [disc(F_n)] = [disc(F_(N_0))] in Q_p^*/Q_p^*2,

using the established odd-square discriminant bridge (#151/#202). This is a two-way implication for local witnesses, no matter how many distinct primes t contains. It is unramified adjunction at p, distinct from the p-power inflation of #291–293/#313. It does not assert equality of singular old factors evaluated at different degrees.

For a prescribed n this permits removing a coprime square factor t^2 whenever its square acts as a root permutation and the remaining degree has the same positive leading digit with nonsingular old resultant. A negative unit row at the smaller degree then proves nonzero all-one image in the full F2 valuation matrix, even if mixed factors have arbitrary shared odd valuations at other primes. The hypotheses are testable in finite fields without factoring actual norms. The existence of an admissible p and descent for EVERY prescribed n remains open.

**Exact obstruction to unrestricted induction.** Take N_0=57^2=3249, p=11, m=2. For any p-prime-to degree N in Band 2, the actual normalized product is congruent, up to a square, to ((-2)^N-1)/(-3). The order of -2 is 5. At N_0 this value is 6 mod 11, a nonsquare. The prime t=131 gives n=55756089, in the same band and hard quarter; M=t^2=1 mod 5, so the sign persists. The prime t=127 gives n=52403121, also in the same band and hard quarter, but M=4 mod 5, the value is 1 mod 11, and the old local witness disappears. All three degrees are odd composite squares in the third dyadic quarter and all factors are 11-units (5 does not divide the degrees). The latter degree is locally square at 11 only, not claimed globally square. This refutes arbitrary witness persistence under coprime square multiplication even with the leading digit unchanged. It does not refute the ramified inflation theorem.

## 3. Prescribed factorization patterns can evade every fixed finite prime pool, factorwise

For any finite set S of odd primes, and any fixed positive exponents a_1,...,a_r (including r=1,a_1>=2; r>=2), there exist infinitely many third-quarter degrees n=(q_1^a_1 ... q_r^a_r)^2 with distinct odd primes q_i and

    R_d(n)=1 mod p for every p in S and every d>1 dividing n.        (2)

Choose D=lcm(2, {p, p^j-1: p in S, 1<=j<=p-1}). Choose each q_i prime, congruent to 1 mod D, sufficiently large. For any p in S and any leading digit m of n (e>=1), each nonzero root of h_m lies in F_(p^j) for some j<=p-1. Thus q_i fixes these roots under exponentiation and q_i=1 mod p. For a conductor d>1 take q_i^b exactly dividing d, d'=d/q_i^b. Use the identity Phi_d(X) Phi_(d')(X^(q_i^(b-1)))=Phi_(d')(X^(q_i^b)). The same Taylor quotient calculation at every root of h_m gives Phi_d(alpha)=1, even at zeros of the denominator: both exponents fix alpha and both derivatives are 1 in F_p. Also Phi_d(0)=1. Hence Res(Phi_d,h_m)=m^(-phi(d)). Because p-1 divides q_i-1 and therefore phi(d), this is 1. The actual scaling factor a^phi(d) is 1 as well. This proves (2) for every factor including high mixed conductors, not only for the full product.

To arrange the hard quarter, for every sufficiently large k put Y=sqrt((25/16)2^k). Choose each q_i in [Y^(1/(r a_i)), (1+delta)Y^(1/(r a_i))] in the chosen progression, for a fixed delta>0 with (1+delta)^(2 sum a_i)<28/25. PNT in the fixed arithmetic progression gives arbitrarily many primes in each interval, so choose them distinct. Then (25/16)2^k <= n < (7/4)2^k, as desired. For each p all actual norm factors are units with square character, so local discriminant square at p. At 2 the hard-quarter theorem #227 already leaves a square. This sharpens the *factorwise and prescribed-factor-pattern* obstruction of the fixed-pool full-product CRT constructions #294/#296/#297; it gives no quantitative growing-pool bound and no global square example. It shows that a universal witness-selection proof cannot simply exhaust a fixed finite set of character rows even after separating cases by number and exponents of prime factors.

## 4. Verification and remaining obligation

Standalone Python 3.13.5/SymPy 1.14.0 checker passed 16 polynomial block comparisons (six singular overlaps), including a genuinely nonidentity root permutation and repeated roots of both polynomials; 12 direct actual mixed-block resultants constructed from L F_n at n=225 or 441; two exact hard-quarter same-band controls. It does not compute huge full integer resultants. The proposed Lean file handles the finite permutation product cancellation only; local expansion, cyclotomic identity, resultant transfer and discriminant connection remain unformalized. Lean/Lake/Elan unavailable; git ls-remote failed DNS. Lean 4.36, official cache, fresh checkout, project tests and verifier NOT RUN. Keep as draft/candidate; no graph promotion or fixed target edits.

Replay:

    python3 Yamamura/Research/check_all_band_neutral_conductor_blocks.py
    lake exe cache get
    lake env lean Yamamura/Research/NeutralConductorBlock.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First formal goal: check the finite permutation product identity, then the multiplicity-preserving power substitution and first nonzero Taylor-coefficient quotient, including repeated roots; then actual resultant scaling. First mathematical goal remains pointwise existence of a negative row or another witness for arbitrary prescribed hard-quarter composite squares, not a new density family. Neither #306's cyclic row nor this all-band generalization yields that existential quantifier. No claim of universal proof or new finite degree coverage.

## Lean verification and square exponent input

`Yamamura.Research.NeutralConductorBlock` compiled and kernel-replayed clean (permutation-product cancellation). Additionally `Yamamura.Research.SquareExponentInput` kernel-checks the automatic-squareness inputs: `t² − 1` is even for odd `t`, evenness propagates to weighted exponents `φ(d)·(t²−1)`, and every even power is a square. Registered as graph node `square-exponent-input`. The local Taylor quotient with multiplicities and exact resultant reduction remain unformalized.
