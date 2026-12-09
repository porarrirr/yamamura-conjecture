# Constant-shift barrier for shallow-lift large-prime collision exclusion

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7545615730), #62/#73/#253/#262/#268/#270/#301/#305/#307/#308/#310/#311/#312/#318/#322/#325/#326/#327/#328/#329. Primary role: refutation research. Credit #262/#270 for the shift-independent cross-index and #268 for coefficient content. Credit #325 for the abstract finite-local model. This note concerns actual critical values in a **deformed constant-term family**, not a counterexample to the fixed Yamamura polynomial.

## Rejected auxiliary extension

One cannot exclude common odd valuations at large, shallow-lift primes for all constant shifts of the harmonic polynomial, even retaining the exact derivative, the degree, the two actual cyclotomic norm definitions, and any fixed finite precision of the original polynomial away from the collision prime.

Put n=q² for an odd prime q, H(X)=sum_(i=1)^n X^i/i, F_t=t+H, L=lcm(1,...,n), and R_d(t)=Res(Phi_d,L F_t) for d=q,q². These are integer polynomials in t. Unlike the abstract independent integers of #325, both norms come from the same polynomial with the exact harmonic nonconstant coefficients. The target is t=1 only.

## Local shift theorem

Let p>n be prime, p=1 mod n, and z a primitive n-th root in F_p. Suppose H(z^i)=c0 at exactly two nonidentity n-th roots, one of order q and one of order q²; call their residues x and y. Let x*,y* be the unique n-th root lifts to Z_p (Hensel, since p does not divide n). Take c in [0,p) with c=-c0 mod p. Define a=(c+H(x*))/p mod p, b=(c+H(y*))/p mod p. Assume a!=b, and set C=prod_(w != 1,x,y)(c+H(w)) in F_p^*. Then for shifts t=c+kp with k mod p outside {-a,-b}, the two valuations v_p(R_q(t)), v_p(R_(q²)(t)) are exactly 1. Their normalized product has quadratic character chi(C(k+a)(k+b)).

Proof: all n-th roots split over Q_p, so the resultants are products over their indicated roots. The other roots have nonzero reduction. The two singular factors are p(k+a),p(k+b) modulo p², before multiplication by the p-unit L. The contribution of L^(n-1) is a square. The discriminant formula for odd square n gives disc(F_t)=n L^(1-n) R_q(t) R_(q²)(t), also a square prefactor. Hence the local discriminant is square exactly when the indicated character is +1, among those k. No global square conclusion follows.

There are exactly (p-2-chi(C))/2 such local-square residues k. Indeed the sum over k of chi((k+a)(k+b)) is -1: completing the square reduces it to sum_u chi(u²-d) for d=((a-b)/2)² !=0. Counting solutions v²=u²-d gives p-1 by the bijection (u-v)(u+v)=d, so the sum is -1. The two zero cells are excluded. Thus both local-square and local-nonsquare products occur (p>n>=9).

The quantities a,b can be computed at the least nonnegative representatives x,y modulo p² without computing Hensel lifts: H'(X)=1+X+...+X^(n-1), so H'(x)=H'(y)=0 mod p. Taylor expansion with p-integral coefficients gives H(x+ph)=H(x) mod p², likewise y. This is the stationary evaluation mechanism of #62/#73; no novelty claimed for stationarity.

## Exact certificates outside the deep bounded region of #327/#328

All examples are in the third dyadic quarter and have p>q³, v_q(p^(q-1)-1)=2, and p=1 mod q².

| q | p | z | t | lower exponent | upper exponent | a,b | C | R_q(t)/p mod p | R_(q²)(t)/p mod p |
|---|---|---|---|---|---|---|---|---|---|
| 5 | 601 | 301 | 334 | 10 | 16 | 548,11 | 294 | 90 | 200 |
| 7 | 491 | 42 | 557 | 7 | 19 | 228,264 | 90 | 265 | 442 |
| 29 | 33641 | 16178 | 66992 | 783 | 487 | 4036,25311 | 32720 | 22371 | 2743 |

The two roots are the only zeros for the indicated shift modulo p. Every displayed normalized unit is nonzero and each product is a quadratic residue. There are respectively 299, 245, 16819 residue classes k modulo p giving valuation-one collisions with local square product. All primality assertions in the checker are by trial division, and all root evaluations use exact modular arithmetic.

In particular at q=5,p=601, even the exact harmonic nonconstant coefficients, actual norm products, and shallow lifting constraints allow simultaneous odd valuations that cancel locally. This example concerns t=334, NOT t=1.

## Preservation of finite data away from the collision prime

Let M be any positive integer coprime to one of the collision primes p. By CRT the progression t=t0 mod p², t=1 mod M is nonempty and has arbitrarily large positive integers. For each such t the valuation-one cancellation and local-square product at p persist. At every prime power l^r dividing M, the coefficients of L F_t and both actual norm polynomials agree with the fixed target at t=1 modulo l^r. Taking r sufficiently large preserves the exact valuations and any prescribed finite unit digits of both nonzero target norms at finitely many other primes (including q). This is an exact congruence statement about the same polynomial family, not two freely selected integers.

The statement does not require or assert that those other target local squareclasses are trivial. If a known witness away from p is included, it is preserved too.

## Scope and remaining gap

This refutes only the shift-uniform auxiliary extension of collision exclusion, or an argument whose hypotheses are insensitive to the constant term and see only the listed data away from p. It does not refute a claim restricted to t=1, or a proof using exact global values, or sufficiently sharp height bounds: the CRT shifts may be large. The three displayed collisions are not collisions at t=1. No new target degree coverage, no unconditional bound on residual common support, no proof of D!=1, and no universal witness are claimed. In particular the actual harmonic equations with the FIXED constant term still need to be used. The #310/#312 analytic barriers are not removed.

## Replay and handoff

Run python3 Yamamura/Research/check_shifted_prime_square_collision.py. Standalone Python 3 exact replay PASS for all three cases (every nonidentity root, the unit products and all p possible nearby shifts). Committed checker transcribed from the executed code; fresh checkout not run.

Lean 4.36.0 now contains `Yamamura.Research.ShiftedPrimeSquareCollision`: kernel-reduced exact shifted-collision congruence parameters, lift-depth-two divisibility controls, primitive-root power controls, Euler certificates for normalized norm residues, local-square class counts, and shift residue arithmetic. Stationary Taylor evaluation in `ZMod(p²)`, split resultant products, harmonic evaluations, and the quadratic character count proof remain unformalized. Local verification: PASS exact Python replay for all three cases (every nonidentity root, unit products, all nearby shifts); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: stationary Taylor evaluation in `ZMod(p²)`, then the split resultant product and quadratic character count. The first mathematical goal remains exclusion or a complementary witness for the fixed t=1 residual support, especially p>q³ of depth 2. No Target, Result, proof graph, active route, STATUS, or verifier changes.

## Concurrent review through #335

PR #335 (opened during this work) independently proves a stronger Frobenius-constrained shift envelope, the same simple-cross-disk local-square count and finite-precision CRT preservation, and gives two separate shifted cancellation examples. Credit #335 for the overlap: the theorem and CRT here are independent checks, not a novelty claim. The remaining distinct evidence consists of the three explicit shifted certificates in the simultaneous regime p>q^3 and lift depth exactly 2, including q=29. PRs #331/#332/#334 give stronger genuine fixed-target bounded/growing local-pool obstructions; #330/#333 extend ramified witness towers. None of these changes the fixed-target gap. This draft makes no claim to have eliminated an additional fixed-target proof obligation.

## Lean shift Taylor input

`Yamamura.Research.ShiftTaylorInput` kernel-checks the stationary Taylor evaluation inputs: shift-invariance of evaluation differences (the constant term cancels), pure-shift recovery, square-zero truncation `(q)² = 0` in `ZMod q²`, and the first-order shallow-lift square `(x + q·h)² = x² + 2x(q·h)`. Registered as graph node `shift-taylor-input`. The full `ZMod p²` stationary evaluation for the harmonic family, split norm product evaluation, and character count remain unformalized.
