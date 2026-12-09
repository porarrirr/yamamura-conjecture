# Simultaneous singular local-row preservation under coprime prime-square inflation

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7545685436), #56 (normalized finite prefixes), #151/#202 (discriminant bridge), #250, #283/#284, #288, #301/#305/#307/#308, #310/#312, #313, #315, #319/#320, #323 (especially Sections 1–3), #325–#328, #329. Primary role: mathematical research. Candidate prose theorem; no formal promotion. The extension is factorwise singular transfer and simultaneous prime-square inflation of an arbitrary fixed seed, not the neutral block identity or fixed-pool escape already in #323.

## 1. Exact theorem

Let N be an odd square in the strict third dyadic quarter, S a nonempty finite set of odd primes not dividing N, and for each p in S set e_p=floor(log_p N), m_p=floor(N/p^e_p). Let L_N=lcm(1,...,N), F_N=1+sum_{k=1}^N X^k/k and R_d(N)=Res(Phi_d,L_N F_N) for d>1 dividing N. Put B_{N,p}=p^e_p F_N in Z_(p)[X]. Assume there is an integer M_p with 1<=M_p<=e_p and
    v_p(R_d(N)) < M_p  for every d>1 dividing N.
These hypotheses permit singular old factors. Set h_p(X)=sum_{i=1}^{m_p} X^i/i in F_p[X], and let Q be any common multiple of 2, all p(p-1) (p in S), and the orders of all nonzero roots of each h_p in the algebraic closure of F_p. Q is finite: each root belongs to some finite field F_{p^f}, f<=m_p. 

There are arbitrarily large primes t=1 mod Q, t not dividing N, such that n=N t^2 is in the same third dyadic quarter (not necessarily the same k) and, simultaneously for every p in S:
* For every old d>1 dividing N, v_p(R_d(n))=v_p(R_d(N)) and [R_d(n)]=[R_d(N)] in Q_p^*/Q_p^{*2}.
* For every d|N (including 1) and a=1,2, R_{d t^a}(n)=1 mod p.
* Therefore the local valuation matrix on S is exactly its old matrix with zero columns appended; the full matrix of local squareclasses is likewise unchanged on old columns and has trivial new columns. In particular [disc(F_n)]=[disc(F_N)] in Q_p^*/Q_p^{*2} for all p in S, even when an old norm is singular.

The pointwise transfer itself does not require PNT: it holds for any prime t satisfying the displayed congruences, coprimality, and the following finite-prefix matches. PNT in the fixed progression is only used for the existence of arbitrarily large suitable t.

## 2. Exact normalized harmonic prefix identity

Write E=floor(log_p n), M=M_p, e=e_p and assume E>=e. If
    floor(n/p^(E-j)) = floor(N/p^(e-j))  (0<=j<M),
then
    B_{n,p}(X) = B_{N,p}(X^(p^(E-e))) mod p^M.
Indeed the term k=p^(E-j)i, p not dividing i, in p^E F_n has coefficient p^j/i. Terms with j>=M and the constant term p^E vanish. The surviving sum is exactly
    sum_{j=0}^{M-1} p^j sum_{1<=i<=floor(n/p^(E-j)), p not dividing i} X^(i p^(E-j))/i.
The matched floors give the identity, including every coefficient; e>=M is essential here to discard the old constant too. No approximation to a huge integer determinant is involved.

Since p does not divide d, X->X^(p^(E-e)) permutes the primitive d-th roots in characteristic zero. Thus, taking the monic resultant modulo p^M (integral coefficients in Z_(p)), 
    Res(Phi_d,B_{n,p}) = Res(Phi_d,B_{N,p}) mod p^M.
The norms on the right and left are p-integral, and multiplication by the unit (L_N/p^e)^phi(d) or (L_n/p^E)^phi(d) respectively gives the actual integral norms. Consequently if the old valuation v is <M, then both valuations are v and the ratio of normalized norms is 1 mod p after dividing by p^v. Hensel's lemma says such a unit is a square for odd p. The omitted scaling units are squares since phi(d) is even for odd d>1. This proves the exact individual squareclass transfer even at singular old factors. Compare #56's finite-prefix method and #323 Section 2, which requires nonsingular old factors for this descent.

## 3. Individual new conductor units (not just block cancellation)

Let t be a prime coprime to N with t=1 mod Q. For d|N and a>=1 the cyclotomic identity
    Phi_{d t^a}(X) Phi_d(X^(t^(a-1))) = Phi_d(X^(t^a))
holds, including d=1. Over F_p at a nonzero root alpha of h_p both exponent maps fix alpha. Let k be the multiplicity of alpha in Phi_d mod p (possibly zero). Both substituted polynomials have multiplicity k, because their derivatives of the inner maps at alpha are nonzero. Taking the ratio of their first nonzero Taylor coefficients gives
    Phi_{d t^a}(alpha) = (t alpha^(t^a-t^(a-1)))^k = 1.
This avoids dividing by zero even when the old norm is singular. At alpha=0 the new cyclotomic polynomial has constant term 1. Hence Res(Phi_{d t^a},h_p) = (1/m_p)^phi(d t^a), with no sign since phi(d t^a) is even. The actual leading-band reduction L_n F_n = (L_n/p^E) h_p(X)^(p^E) mod p then gives
    R_{d t^a}(n) = ((L_n/p^E)/m_p)^phi(d t^a) = 1 mod p,
because p-1 divides t-1 and divides phi(d t^a). This is the fixed-seed application of #323's Section 3 quotient argument; no priority claim for the quotient itself. It strengthens the use of neutral mixed blocks to individually trivial new columns.

## 4. Simultaneous existence and exact descent

The finite vector (2 log(2)/log(p))_{p in S} has arbitrarily large positive integer return times j to any neighborhood of zero modulo Z^S, by the pigeonhole proof of simultaneous Dirichlet approximation. Indeed the difference of two of sufficiently many points in a sufficiently fine finite partition has each coordinate close to an integer; if the resulting differences stayed bounded as the mesh tends to zero, one would be an exact return and its multiples suffice.

Choose integers delta_p approximating 2j log(2)/log(p). For t/2^j close to 1,
    N t^2 / p^(e_p+delta_p) = (N/p^e_p) (t/2^j)^2 p^(2j log(2)/log(p)-delta_p).
For every p and j-index 0<=i<M_p the number N/p^(e_p-i) is strictly between consecutive integers because p does not divide N and e_p-i>=1. In particular all finite-prefix floor constraints hold in an open neighborhood of the target vector. The third dyadic quarter likewise holds in an open neighborhood of N/2^k. Choose fixed sufficiently small epsilon>0 and fixed sufficiently small simultaneous return tolerance to ensure all these inequalities for every t in [2^j,(1+epsilon)2^j]. For each sufficiently large return time, the prime number theorem in the fixed progression 1 mod Q gives a prime in that interval, since the difference of the two counting functions is asymptotic to epsilon 2^j/(phi(Q) j log 2). Taking t>N ensures coprimality. This gives the stated arbitrarily large primes.

For n odd square, n=1 mod 4 and F_n'=G_n=(X^n-1)/(X-1), the rational discriminant is n Res(G_n,F_n). The positive scalar n L_n^(1-n) is a rational square, so its squareclass is the product of the actual cyclotomic norms. Sections 2–3 imply equality of the full local squareclasses. Conversely, at a given n=N t^2 satisfying the pointwise hypotheses, these rows can be descended without evaluating any new conductor at higher precision.

This removes the nonsingularity restriction from #323's coprime-prime-square descent whenever finite matched prefixes certify all old depths. It also establishes a fixed-row obstruction to any proposed induction claiming that adding a new prime to a fixed square seed must increase the rank of the observed local valuation or character matrix: there are arbitrarily large hard-quarter extensions with exactly the same old rows and individually trivial new columns. This is not a counterexample to the conjecture, nor to a degree-adaptive witness selection theorem. It does not remove the need for a new prime when every observed old row is trivial. It makes no claim when M_p>e_p or a valuation is >=M_p.

## 5. Exact actual harmonic controls

For N=635^2=403225, p=11, t=48731 (trial-division prime), n=957542585314225, both N and n are hard-quarter. Here e=5, E=14, M=2, prefix (2,27), t=1 mod 110. The only nonzero root of h_2 is -2=9 mod 11, of order 5. The four primitive fifth roots modulo 121 are 3,9,27,81, and the actual normalized values of B at both degrees are 46,11,111,12 respectively. Thus the normalized R_5 is 22 mod 121 at both degrees, v_11(R_5)=1, and all other old factors are units. Every newly added conductor is 1 mod 11 by Section 3. The unique odd valuation persists to the 15-digit degree without assuming nonsingularity or computing a huge integer resultant.

Simultaneous singular seed: N=911055^2=830021213025 is hard-quarter, coprime to 11*19. At p=11 the prefix is (2,32), e=11, normalized R_5=33 mod 121. At p=19 the prefix is (2,48), e=9, normalized R_9=38 mod 361. Each h_2 has one nonzero root of order 5 and 9 respectively. Hence both valuation rows have exactly one odd entry and satisfy M=2. The simultaneous existence theorem applies with Q=lcm(2,11,19,10,18)=18810. No explicit simultaneous enlarged prime was certified; the proof supplies its existence.

The checker uses exact integer arithmetic and tests compressed/direct values independently, primitive Hensel roots and the actual local norm products. It does not compute the entire huge resultant. Local Python execution passed. Lean 4.36.0 now contains `Yamamura.Research.SingularLocalRowInflation`: kernel-reduced exact seed and inflated degrees, hard-quarter inequalities, matched finite prefixes, primitive-root count, normalized norm product, `h_2` root certificate, simultaneous singular residue controls, order modulus, and inflation congruence. The coefficientwise congruence in `Z_(p)[X]`, resultant compatibility, individual cyclotomic quotient at singular roots, local squareclass comparison, simultaneous approximation, and fixed-modulus PNT remain unformalized. Local verification: PASS exact Python checker (78 direct/prefix evaluations, four direct seed-root evaluations, two equal split norms, two simultaneous singular seed norms); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: the coefficientwise congruence in `Z_(p)[X]` and resultant compatibility; then the individual cyclotomic quotient at a singular root and the local squareclass comparison. Analytic existence can be isolated as fixed-modulus PNT plus simultaneous approximation. First remaining mathematical obligation: for each prescribed hard square (including prime squares and singular cases with no matched descent), find a p with negative full local squareclass or exclude actual large-prime collisions and D=1 globally. The GRH absolute-zero-sum obstruction #310/#312 is not bypassed universally. Neither #329's tower nor this theorem resolves all degrees.

Replay:
    python3 Yamamura/Research/check_singular_local_row_inflation.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No modifications to Target, Result, proof graph, STATUS, route, workflows or verifier.

## Lean Frobenius substitution input

`Yamamura.Research.FrobeniusSubstitutionInput` kernel-checks the first formal goal inputs: composition evaluation `eval x (P.comp Q) = eval (eval x Q) P`, Frobenius substitution `eval x (P.comp X^p) = eval (x^p) P` (the resultant-under-Frobenius input), pointwise sum congruence, and coefficientwise `ZMod m` congruence transport for evaluations (the harmonic prefix congruence input). Registered as graph node `frobenius-substitution-input`. Local squareclass equality, singular cyclotomic quotient evaluation, and fixed-modulus PNT interface remain unformalized.
