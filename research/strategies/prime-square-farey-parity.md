# Exact common odd support by Farey differences of relative matching contents

Refs #1 (scope comment 7549149088), #340/#341/#348/#356/#362/#366/#369/#370. Primary role: mathematical research. Candidate prose theorem, not a universal nonsquareness result.

## 1. Fixed actual norms

For an odd prime q let n=q², L=lcm(1,...,n), A=L F_n (constant term L). Set K=Q(zeta_q+zeta_q^-1), E=Q(zeta_(q²)+zeta_(q²)^-1), m=(q-1)/2. As in #366, let a=A(zeta_q)A(zeta_q^-1), c=N_(E/K)(A(zeta_(q²))A(zeta_(q²)^-1)). Thus U=N_K(a)=R_q and V=N_K(c)=R_(q²) are the actual positive integer norms, both q-units. The latter follows directly since A mod q is (L/q²) X^(q²). No auxiliary critical polynomial is substituted.

For positive integer u,v define the powered relative matching content
    C_(u,v)=prod_(sigma in Gal(K/Q)) N((sigma(a)^u,c^v)).
Here N on ideals means absolute ideal norm and the parentheses denote the sum of the two principal ideals. It is also the product of contents of the norm pencils N_K(sigma(a)^u T+c^v), by the Gauss valuation argument in #366. This definition uses only lower-field integral ideal arithmetic after relative compression; it does not require the full upper rational determinant.

For p≠q, use p-adic valuations normalized by v(p)=1 and list a_i,c_j over the m embeddings into a splitting field, repetitions of local valuations included. Unramifiedness gives nonnegative integer valuations x_i=v(a_i), y_j=v(c_j). Transitivity of embeddings, or the ideal norm formula with residue degree f, gives exactly
    v_p(C_(u,v))=sum_(i,j) min(u x_i,v y_j).
Indeed each matching ideal contributes f times the sum over primes P above p; for each pair P,Q there are f matching automorphisms, so the coefficient of each minimum is f², the same as in the embedding sum. At q the contents are units. Choose an integer H≥1 bounding every x_i,y_j for all p. For example H=2qm ceil(log_2(T+1)), with T=A(1), works by positivity and the triangle inequality on all complex conjugates: U≤T^(2m), V≤T^(2qm); each normalized nonnegative valuation is at most log_2(max(U,V)). No factorization is needed for this bound.

## 2. Exact valuation-ratio isolation

For coprime positive r,s≤H choose integers b,d>H with b*r=1 mod s and d*r=-1 mod s. Set a0=(br-1)/s, c0=(dr+1)/s, k=(b+d)/s. The three are positive integers, with a0+c0=kr and b+d=ks. We have a0/b < r/s < c0/d. No other positive rational x/y with 1≤x,y≤H lies strictly between these neighbors: a distinct rational with denominator y≤H differs from r/s by at least 1/(sy), whereas each endpoint differs by 1/(sb) or 1/(sd), strictly smaller.

For all 0≤x,y≤H,
    k min(sx,ry)-min(bx,a0 y)-min(dx,c0 y)
      = gcd(x,y) if x,y>0 and sx=ry, else 0.
Proof: for zero x or y all minima vanish. Below the left endpoint all minima choose multiples of x, giving (ks-b-d)x=0. Above the right endpoint they choose multiples of y, giving (kr-a0-c0)y=0. Only x=rt,y=st with positive integer t remains. The first minimum is rst, the second a0 st, and the third drt. Subtraction gives (br-a0 s)t=t=gcd(x,y). This is an exact finite-difference identity, not a heuristic density claim.

Define the rational quotient
    Q_(r,s)= C_(s,r)^k / (C_(b,a0) C_(d,c0)).
The preceding identity and q-unit property prove that it is a positive INTEGER, and its valuation is exactly the sum of gcd(x_i,y_j) over positive pairs of valuation ratio r/s. All ratios are of actual relative norm valuations. Each Q is independent of the particular admissible neighbors or a larger H once the bound holds.

## 3. Exact common parity, not just common support

Form W=prod Q_(r,s) over coprime odd positive r,s≤H. For positive x,y with t=gcd(x,y), the corresponding contribution to v_p(W) is t when x/t and y/t are both odd, and zero otherwise. This contribution is congruent to xy modulo 2: if t is even both sides are even, and if t is odd both sides are odd exactly for odd primitive coordinates. Consequently
    v_p(W) = (sum_i x_i)(sum_j y_j) = v_p(U)v_p(V) (mod 2).
Moreover every contribution is at most min(x,y), hence W divides C_(1,1). Writing sf(N) for the positive squarefree kernel (product of primes of odd valuation), the exact unconditional identity is
    sf(W)=gcd(sf(U),sf(V)).
In particular the two squareclasses [U W] and [V W] have disjoint odd supports. UV is square iff BOTH U W and V W are square. Under UV square, sf(W)=D, and W is square iff D=1. These are exact equivalences, not new restrictions asserted to contradict each other. They provide a parity-specific integer index without factoring the two rational norms, though they require potentially very expensive ideal norm contents and square tests.

At a common odd prime of residue degree f, each pair repeats f² times, so v_p(W)≥f²; this includes f=1 (split) and odd f>1 (nonsplit). Under the existing #253/#305 lift filter f=ord_q(p)=ord_(q²)(p) for common odd primes, so the familiar weighted D divisor also divides W. Further, C_(1,1) divides the direct all-cross minimum content of #362: for each lower embedding and relative upper fiber, min(x,sum y)≤sum min(x,y). Hence W divides that exact common-zero content, which in turn divides the aligned/cross indices described in #362/#370. This compares the new parity index to prior support indices without claiming a smaller asymptotic height. #340's nonsplit content restrictions still apply to sf(W).

Strict synthetic example (not harmonic): valuation vectors (1,1,0) and (0,0,2) at a split prime give C_(1,1)=p² but W=1; both supports are common, but neither total has odd valuation. The vectors (1,2,0) and (0,0,3) give W=p and both total valuations odd. The exact same-field matching framework is credited to #366, and the powered pencil/all-depth minimum method to #362. The distinct proposed delta is the Farey difference isolating valuation ratios and the exact parity-intersection identity, not priority on matching or common support.

## 4. Scope, limits and verification

No universal bound log W=O(q), no unconditional linear lower bound on nontrivial D, and no exclusion of D=1 are proved. Indeed W may be a square even with many common primes; a uniform bound on the ordinary support index alone cannot exclude both U and V being squares. No newly solved degree or actual strict index example is claimed. This is an exact reduction of odd/odd extraction; it does not close the prime-square obligation. A genuine next step is to bound the odd-ratio quotients for actual harmonic coefficients, or prove U W or V W nonsquare uniformly, including when W is square. The general parity identity does not itself supply that step.

Local Python exact replay: 3,603,057 scalar cells (all H≤30), 200 deterministic integer-content models, two strict synthetic controls PASS. Independently computed actual exact norms q=3,5,7 using SymPy cyclotomic resultants: bit lengths (22,68), (138,693), (427,2998), each gcd 1 (known examples, not new coverage). These checks do not verify the general ideal-norm bridge. Checker transcribed from executed local scripts. Lean 4.36.0 now compiles `Yamamura.Research.PrimeSquareFareyParity` with no `sorry`: kernel-checked left/right/center min-region identities, exact hard prime-square dimensions, and replay dimensions. Bounded valuation-ratio isolation, powered relative matching contents, ideal norm formulas, Farey quotient integrality, parity-intersection extraction, squarefree kernel equality, and actual resultant bridges remain unformalized. Local verification: PASS exact Python checker (3,603,057 scalar cells, 200 integer-content models, 2 strict controls) and independent q=3,5,7 SymPy resultant comparisons; PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. The proof graph/Target/Result/STATUS/verifier are unchanged. Draft per AGENTS.md.

First formal goal: check the elementary min lemmas, then prove bounded rational isolation, powered ideal norm formula and parity summation. Next commands:
    python3 Yamamura/Research/check_prime_square_farey_parity.py
    lake exe cache get
    lake env lean Yamamura/Research/PrimeSquareFareyParity.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Reviewed main AGENTS/STATUS/graph/root issue/literature/failure directory and latest PR metadata through #372; focused full notes #311/#322/#328/#366/#370 plus descriptions of #340/#341/#345/#346/#348/#352/#356/#359/#360/#362/#363/#364/#365/#367/#369. Not an exhaustive line-by-line audit of every related branch.

## Lean verification status

`Yamamura.Research.PrimeSquareFareyParity` now compiles under Lean 4.36 and is kernel-checked: the three min-region identities (`left_region`, `right_region`, `center_region` — the exact Farey-neighbor decomposition `k·min(sx,ry) = min(bx,ay)+min(dx,cy) (+t at the center)` underlying valuation-ratio isolation). Registered as graph node `farey-parity-input`. Bounded ratio isolation, the ideal norm formula, and the parity bridge remain unformalized.
