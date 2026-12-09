# A Stepanov bound for simultaneous actual cyclotomic support

Refs #1 (target/exploration), scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7542520618, #69/#76/#84/#96/#151/#202/#227/#228/#231/#235/#251/#253/#254/#255/#256, concurrent #260. Primary role: mathematical research. Prose proof candidate, not Lean-verified. No Target, Result, graph, route or verifier changes.

## 1. Exact theorem

Let n>=2 be an integer and p>n prime. In F_p[X] put

    f(X)=1+sum_(k=1..n) X^k/k, Q_n(X)=1+X+...+X^(n-1).

For positive integers A,B,C,D satisfying

    AB <= n, D <= p,
    ABC > AD + D(D-1)/2,

and arbitrary u,v in F_p (v nonzero), the number of DISTINCT geometric points x in the algebraic closure of F_p, x!=0,1, such that f(x)=u and x^n=v is at most

    floor((A-1+n(B+C-2))/D).                         (1)

In particular set t=floor(n^(1/3)), A=D=t^2, B=t, C=2t. All inequalities hold, including D<p, because ABC=2t^4 and AD+D(D-1)/2=(3t^4-t^2)/2. Then

    deg gcd(f,Q_n) <= K(n)
    K(n)=floor((t^2-1+n(3t-2))/t^2)=O(n^(2/3)).       (2)

The elementary bound floor(n/2) can still be intersected with this bound. The order n^(2/3) replaces the linear budget for all critical roots together, with no restriction on p/n, splitting type, or relative lifting defects. In particular the bound counts non-rational roots over F_p as well as split roots. It is not the assertion that all F_n mod p roots are O(n^(2/3)).

The method adapts the classical Stepanov treatment of the finite logarithm (Heath-Brown and Mit'kin; survey Chen, Kayal, Wigderson, *Partial Derivatives in Arithmetic Complexity and Beyond*, section 8.4, https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/CKW11/CKW11.pdf). The exact n-dependent all-geometric-root claim below is proved directly rather than invoking a finite-field rational-point bound for a different polynomial.

## 2. Jet independence: an elementary differential proof

Work over F_p. Let V be the vector space of polynomials g(X,Y) of X-degree <A and Y-degree <B. The evaluation map

    V -> F_p[X]/(X^n), g -> g(X,f(X)) mod X^n

is injective when AB<=n<p.

Proof. Define the differential operators

    delta=(1-X)d/dX, T=(1-X)partial_X+partial_Y.

The exact identity delta f=1-X^n gives, with E(g)=g(X,f(X)),

    delta E(g)=E(Tg)-X^n E(partial_Y g).

Inductively delta^j E(g)-E(T^j g) is divisible by X^(n-j+1) for 1<=j<=n. In fact delta lowers X-adic order by at most one and the new error is a multiple of X^n. If E(g) is divisible by X^n, evaluation at X=0 gives E(T^j g)(0)=0 for 0<=j<AB.

Change coordinates to W=1-X, so T=-W partial_W+partial_Y. Write g=sum_(a=0..A-1) W^a g_a(Y). The summand W^a F_p[Y]_<B is annihilated by (T+a)^B. The scalars -a are distinct modulo p, and the product M(Z)=prod_(a=0..A-1)(Z+a)^B of degree AB annihilates V. Consequently the functional E(T^j g)(0)=0 for j<AB implies E(P(T)g)(0)=0 for every polynomial P, by reduction modulo M.

By polynomial CRT choose idempotent projectors P_a(Z) equal to 1 modulo (Z+a)^B and 0 modulo every other (Z+b)^B. Applying (T+a)^j P_a(T) isolates W^a g_a^(j)(Y). Evaluation at W=1,Y=f(0)=1 gives g_a^(j)(1)=0 for 0<=j<B. Since B<=n<p, all j! are units and Taylor expansion implies g_a=0. This proves injectivity.

It follows that if a nonzero polynomial Psi(X,Y,Z) has separate degrees <A,<B,<C, then

    psi(X)=Psi(X,f(X),X^n)

is nonzero. Indeed take the lowest Z-power c with nonzero coefficient g_c(X,Y). If psi=0, divide by X^(nc) and reduce modulo X^n; the jet independence just proved gives a contradiction.

This nonvanishing argument uses n, not p, as the jet length. It avoids any degree<p requirement on the final auxiliary polynomial, which can have degree larger than p.

## 3. Auxiliary multiplicity over the algebraic closure

Define a derivation on F_p[X,Y,Z]:

    L = X(1-X) partial_X + X(1-Z) partial_Y
        + n(1-X) Z partial_Z.

It commutes with the substitution (X,Y,Z) -> (X,f(X),X^n), where the derivation on the substituted polynomial is X(1-X)d/dX. This follows from (1-X)f'=1-X^n and the ordinary derivative of X^n.

Take Psi with separate degrees <A,<B,<C and impose the polynomial identities

    (L^j Psi)(X,u,v)=0 in F_p[X], for 0<=j<D.

Each application of L increases X-degree by at most one, so the jth identity imposes at most A+j homogeneous linear conditions on the ABC coefficients. Their total is AD+D(D-1)/2. The strict inequality in the theorem supplies a nonzero Psi. Section 2 ensures psi is nonzero, and deg psi<=A-1+n(B+C-2).

At any geometric common point x with f(x)=u, x^n=v and x!=0,1, the first D iterates of X(1-X)d/dX on psi vanish. The jth iterate has ordinary derivative of order j with leading coefficient (X(1-X))^j, with lower derivative orders otherwise. Induction thus forces psi^(j)(x)=0 for j<D. As j<p, j! is nonzero, so x has multiplicity at least D in psi. This argument takes place over the algebraic closure, not just the base field. Counting multiplicities proves (1). For (2) use u=0,v=1: Q_n has distinct nonidentity nth roots because p>n.

## 4. New global conductor budget

Let n be odd, L_n=lcm(1,...,n), A_n=L_n F_n over Z, R_d=Res(Phi_d,A_n) for 1<d|n. For p>n let a_d be the number of distinct irreducible factors of Phi_d mod p dividing f mod p. Every such factor has degree ord_d(p); distinct conductors have disjoint roots. Since L_n is a p-unit and all cyclotomic factors are separable,

    sum_(d|n,d>1) a_d ord_d(p) = deg gcd(f,Q_n) <= K(n).  (3)

In particular for ANY set S of supported conductors, with no shared relative degree assumption,

    sum_(d in S) ord_d(p) <= K(n).

If n is an odd square, [disc(F_n)]=[prod R_d] by the #151 bridge. Under global squareness the set S_p={d:v_p(R_d) odd} has even cardinality, its residue degrees are odd, and (3) applies to the same S_p at every p>n. The actual harmonic differential equation thus imposes a simultaneous constraint independent of the common-lifting-defect budget of #253–#255, which should also be intersected with it. In particular for a prime not dividing n, with J=d/gcd(d,p^ord_rad(d)(p)-1), B0=ord_rad(d)(p), the earlier J(J+1)B0<=n and the new JB0<=K(n) are both necessary for p>n to divide R_d. The new inequality makes no assertion on valuation parity of an allowed support.

## 5. Strict hard-quarter separation from the preceding capacity

Take a=10331, b=11279, s=ab, n=s^2=13577690862175801, p=65355846144702199. Exact integer comparison gives (3/2)*2^53<=n<(7/4)*2^53. The primes a,b,p have checked primality certificates (p-1=2*3*1091*4049*7433*331739, all factors checked by trial division, and 3 is a Lucas primality witness).

The exact orders are

    ord_(a^2)(p)=53359615,
    ord_(b^2)(p)=5639,
    B0=ord_(ab)(p)=29125435,
    J=a=10331,
    ord_n(p)=300894868985 (odd).

The previous single-conductor bound #253 is satisfied: J(J+1)B0=3108845786353020 <= n. Even the earlier relative-degree test over every L|n, L<n, with ord_n(p)=L ord_(n/L)(p) permits this conductor: the eligible L are 1 and 10331, and both satisfy L(L+1)ord_(n/L)(p)<=n. But t=238566 and K(n)=170740838003 < ord_n(p). Therefore p cannot divide the actual R_n, rigorously excluding a support that passes the preceding capacity/order conditions. This is not a newly certified nonsquare degree. More generally every prime p'>n congruent to p modulo n has the same orders and is excluded by the same inequality; Dirichlet's theorem ensures infinitely many such primes. The explicit p alone needs no analytic theorem.

## 6. Remaining obstruction

The new bound applies to split primes as well (order 1), but it does not by itself rule out the two-vertex split-prime abstract pairing from #255: such pairs fit K(n). The actual local-square collisions of #256 likewise do not contradict (3). A global proof still needs to show that for every hard-quarter odd square, either there is an odd valuation of the total product or a nonsquare unit at some prime. In terms of the new restriction, one would need to prove an unavoidable actual norm incidence outside all even-cardinality support assignments satisfying (3), the earlier capacity bounds and the conductor-character conditions of #260. Nothing here establishes such inevitability. In particular a bound on support size does not imply a bound on the number of exceptional degrees, much less their absence. No GRH assumption is used.

## 7. Verification and handoff

Exact hosted V8 execution of the committed checker function passed 48 independent truncated jet-rank tests, eight direct polynomial gcd controls, three explicit auxiliary nullspace constructions with nonzero substituted polynomial and gcd^D divisibility, plus the strict hard-quarter Lucas primality/order/inequality checks. The checker is not a proof of the asymptotic theorem or of universal witness existence. Lean 4.36.0 now contains `Yamamura.Research.StepanovCriticalOrbitCapacity`: kernel-reduced exact hard-quarter scale, strict order/capacity separation, modular order certificate, and finite-control dimensions. Jet injectivity, generalized-eigenspace polynomial CRT, auxiliary-polynomial dimension and multiplicity, algebraic-closure root count, and conductor support bridge remain unformalized. Local verification: PASS exact Node/V8 checker (48 jet-rank tests, 8 gcd controls, 3 auxiliary constructions, strict Lucas/order/inequality control); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). The first remaining formal obligation is jet injectivity for AB<=n<p using the differential intertwining identity and polynomial CRT of the pairwise coprime annihilators, then linear-algebra dimension, derivative multiplicity over the algebraic closure and the conductor norm support bridge.

Replay:
    node Yamamura/Research/check_stepanov_critical_orbit_capacity.js
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Keep as mathematical proof candidate, no formal promotion. No fixed target, route, graph or verification infrastructure changes.
