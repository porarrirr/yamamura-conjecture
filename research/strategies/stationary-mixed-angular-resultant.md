# Stationary angular resultants without choosing residue-field lifts

Refs #1 (exploration, [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7561328733)), #455/#462 (Newton faces and labeled signs), #465/#466 (signed ideal columns), #467 (actual above-degree signed pair with nonsquare angular unit). Mathematical research. The original question whether every *actual* above-degree signed pair is rescued by its angular unit is left open. This note gives an exact lift-free interface in the depth-one range, including partially split primes and nonsplit active factors; its perturbation criterion concerns only synthetic changes of the numerator.

## 1. Stationary first angular quotient

Let p be odd and R monic over Z_p with squarefree reduction. Let F be integral over Z_p, put S=gcd(Fbar,Rbar) monic, C=Rbar/S, r=deg S. Assume S divides Fbar' (e.g. F'=R); equivalently S² divides Fbar, since S is squarefree and divides Fbar. For **any** monic lift S_0 modulo p², define
~~~
H = (rem(F,S_0) / p) mod p.
~~~
All coefficients of the remainder are divisible by p. The result H does not depend on the lift. Indeed, write F=S_0 Q+p A modulo p², with deg A<r; from S²|Fbar we have S|Qbar. Replacing S_0 by S_0+p D gives remainder p(A−rem(D Qbar,S))=p A modulo p². In particular this agrees with the unique Hensel lift of S as a coprime factor of R; the proof never has to construct that lift or an unramified extension.

Compute U=Res(C,Fbar) in F_p, which is nonzero. If gcd(H,S)=1 then the exact valuation and angular unit are
~~~
 v_p Res(R,F)=r,     (p^(-r) Res(R,F)) mod p = U Res(S,H).
~~~
In the integral quotient of the Hensel factor for S, F acts by multiplication by p times an element reducing to H; its determinant is p^r times an integral unit with exactly the stated reduction. The complementary norm reduces to U. If gcd(H,S) is nontrivial, the formula only returns zero at scale r and at least one branch is deeper; recursive Newton information is still needed. It is not valid to divide by a higher power of p with an arbitrary lift.

For the actual harmonics take p>n, F=F_n, R=G_n. Then F is p-integral, F'=G_n, and p∤n ensures squarefree Rbar. At odd square degrees the discriminant differs from this resultant by the square n, so if r is even, the Legendre character of the displayed unit exactly decides local nonsquareness. The criterion works for nonsplit residue factors as stated; replacing all norms by products over F_p-linear roots would miss them.

## 2. Applying it through partially split fibers

Let any d divide gcd(n,p−1), t=n/d and w have order d in F_p. Then
~~~
G_n(X) = ((X^t−1)/(X−1)) product_(1<=j<d)(X^t−w^j),
~~~
with pairwise coprime factors. The DFT of each residue-class coefficient block modulo t gives the reductions of F_n on all size-t fibers, since the coefficient at X^a is sum_u f_(a+tu) w^(ju). Use the first fiber with X=1 removed. The ordinary resultant of the degree-t remainder against the fiber, or a gcd, identifies singular fibers without enumerating extension-field roots. For t=3 the simple fiber norm is
~~~
Res(X³−z,A+B X+C X²)=A³+z B³+z² C³−3z A B C.
~~~
Then use §1 on each gcd S_j to obtain the normalized valuation/units, including internal non-linear factors. For the mod-p² numerator one must reduce the original F against the chosen lift S_0, or first use the true prime-to-p root lift of w modulo p² for the fiber transform. Substituting arbitrary w values into the preliminary fiber reduction is not warranted at depth one. This puts the fully split check of #467 and the partially split checks in the same arithmetic procedure.

## 3. What the derivative and signed support do or do not determine

Perturb the numerator synthetically by F+p u, u in F_p. It retains the derivative, the entire mod-p polynomial and hence every labeled first singular place, and keeps the complementary U. On the stationary factor H is replaced by H+u, so the candidate angular unit is
~~~
U N(u),   N(Z)=Res_X(S,H(X)+Z).
~~~
Here N is monic of degree r. A root-orbit of S of degree f may carry a value of H of degree d_H dividing f; its contribution to N is the minimal polynomial of -H on that orbit to power f/d_H. Group equal irreducible polynomials across orbits before taking multiplicity parity. Thus N is square iff **all value multiplicities from this pushforward are even**, not iff the root depths come in pairs or the projected norm has even valuation. If N is square, every nonsingular perturbation has the same angular character (that of U); if it is nonsquare, the [Weil bound](https://doi.org/10.1073/pnas.34.5.204) gives approximately half negative and half positive, with error at most O(r sqrt(p)) after removing the at most r singular u. This is a criterion for what the old data can force *without* tracking H. It does not treat the actual harmonic numerator as a free perturbation.

Concrete controls at p=31, n=25:
* Actual G factors with d=5, t=5. Singular S=X²+25X+8, H=14+29X. The two values are 10 and 6, complementary U=1; valuation 2, unit 29, nonsquare. This is a mixed-split computational comparison with #462, not a new degree frontier. Exactly 15 synthetic constant shifts give a negative unit, two are deeper and fourteen give a positive unit, as the character sum for (u+10)(u+6) is -1.
* Synthetic repeated angular value in the same split S: F=S²+31·7, with G unchanged. The square pushed-forward characteristic polynomial makes all thirty nonsingular shifts positive and the remaining one deeper.
* Synthetic active irreducible S=X^5−2 at the same p,n: F=S²+31(1+X), still with this G. All five depths are one, the valuation is exactly 5, and the normalized unit is 15. The pushforward is irreducible of degree five; the 31 shifts have no deeper row and give both characters (10 negative, 21 positive). This is an extension-field control, not an actual numerator.

The exact replay compares the full mixed resultant with an independent p-adic multiplication-matrix determinant, perturbs the coefficient lift of every S in the scan, and checks all three 31-entry shift tables, plus 324 cubic fiber norms. Replay `node Yamamura/Research/check_stationary_mixed_angular.js`. Hosted V8 checks pass. Node CLI, Lean 4.36, cache, fresh checkout, project tests and verifier NOT RUN. First formal obligation: S²|Fbar implies first angular remainder independent of its monic lift; next the multiplicative determinant and pushforward multiplicities. The remaining pointwise task is a constraint on the **actual** H or a distinct noncancellation mechanism, not a restatement of the stationary criterion.

## 4. Bounded actual search (no refutation in this scope)

Exact cyclic transforms covered all 33 cases from odd roots s<=1701 in Q3, with at least one of the 12 conductors certified in #465/#466 satisfying the nonresidue class conditions of the dyadic multiplier; take d=n/t with t in {1,3}, p=a d+1>n prime, a even in [2,18], p<2^25, and gcd(n,p−1)=d. In the t=3 cases the nonrational fibers X³−w^j with 3∤j are irreducible, and the cubic norm checks them as whole orbits. The only case with two distinct singular orbits in this scope is the already-known p=213859, n=106929 in #467. The stationary evaluations at residues 129298 and 168354 give divided values 60269 and 201986, and independent exact DFT complement 47856 gives unit 174388, nonsquare. No actual angular-rescue counterexample found; there is no inference for any primes or degrees outside this small search. Replay `node Yamamura/Research/check_bounded_angular_search.js`; pass `--reference` for only the known row. The transform uses exact integer operations in IEEE double (all intermediate products and sums are below 2^53 under the p bound), and exact BigInt for the stationary p² lifts. The full search is substantially slower than the small mixed-angular checker.

## Lean verification status

`Yamamura.Research.StationaryMixedAngular` compiles under Lean 4.36 and is kernel-checked: nonsquare Euler certificates for the actual angular unit 29 and synthetic unit 15 modulo 31, and the rescued-pair unit 174388 nonsquare modulo 213859 — the angular character core. Registered as graph node `stationary-mixed-angular-input`. Lift-independence of the stationary quotient and the quotient norm bridge remain unformalized.
