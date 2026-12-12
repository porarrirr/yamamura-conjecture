# Exact Frobenius-constrained critical-value shift envelope

Refs #1 (scope comment 7545610214), #62/#73/#235/#253/#254/#262/#268/#270/#283/#284/#288/#301/#305/#307/#308/#310–#313/#315/#318–#320/#322/#323/#325–#331. Role: mathematical research. Paper proof candidate; no new degree coverage or formal promotion.

## 1. Exact uniform bound at good primes

Let n>1, H(X)=sum_{i=1}^n X^i/i, L=lcm(1,...,n), and p>n prime. In an unramified finite extension E/Q_p containing the nth roots of unity, normalize v(p)=1 and let sigma be the arithmetic Frobenius. Partition any collection of nonidentity nth roots into disjoint nonempty Galois-stable conductor blocks A,B. Write a_z=H(z); all a_z are integral. We require that no cross-block critical values are equal in characteristic zero. This follows from the complex injectivity in #270 (or for n=q² and the two pure layers by the elementary argument below). Define

U(c)=prod_{z in A}(c+a_z), V(c)=prod_{z in B}(c+a_z).

For the actual integer norms at c=1 multiply these by L^|A| and L^|B|; L is a p-unit. Allow v(0)=infinity. For each center x in A union B define
delta_x = v(a_x - sigma(a_x)),
W_A(x) = sum_{z in A} min(delta_x,v(a_z-a_x)),
W_B(x) = sum_{z in B} min(delta_x,v(a_z-a_x)).
Set M_p=max_x min(W_A(x),W_B(x)).

**Theorem.** For all integer c for which both products are nonzero,
min(v(U(c)),v(V(c))) <= M_p. The bound is attained at some integer c with both products nonzero. Thus M_p is the exact maximum over all integer shifts, not merely a necessary cross-index upper bound. The same proof works for arbitrary finite multisets of integral elements of a finite unramified extension with no cross equality; stability is used for rational norm interpretation, not the maximum identity.

Proof. If c is rational integral, sigma(c)=c, hence v(c+a_x)<=delta_x. Select a center x maximizing t=v(c+a_x) across both blocks. For every z, ultrametricity and maximality give the exact equality v(c+a_z)=min(t,v(a_z-a_x)): when the two right-hand valuations differ this is the strict ultrametric rule; when equal, ultrametricity gives >=t and maximality gives <=t. Summing yields the asserted upper bound.

Conversely if delta_x is finite, a_x modulo p^delta_x is Frobenius fixed. In an unramified extension the fixed residues modulo p^h are precisely Z/p^h Z: use the unique Teichmuller digit expansion and the fact that the fixed residue field is F_p (including h=0). Thus choose an integer c congruent to -a_x at that precision. Every v(c+a_z) is at least min(delta_x,v(a_z-a_x)), and avoid the finite set of integer shifts that give an exact zero. If delta_x=infinity, a_x is in Z_p; choose c with v(c+a_x) arbitrarily large. Because the two blocks have no equal cross values, one row sum is finite; choose the precision large enough for both truncated row sums to exceed or equal the smaller limiting sum. Again avoid exact zeros. Taking a maximizing x proves attainment. M_p is finite by no cross equality.

At a fully split prime delta_x=infinity for every x, and the exact formula reduces to
M_p=max(max_{x in A} sum_{z in B} v(a_z-a_x), max_{x in B} sum_{z in A} v(a_z-a_x)).
It takes the largest single-center row rather than the sum over all pairs in the ordinary cross-resultant. At nonsplit primes the Frobenius cutoff can further remove entire cross collisions whose common residue is not rational. The all-pair bound of #262/#270 is credited, not claimed as new; the sharp maximum and Frobenius truncation are the delta. #268's scalar-twist content is a different fixed-shift construction.

For q prime, n=q², z primitive of order q², eta=z^q, H(z) expanded in the Q(eta)-basis 1,z,...,z^(q-1) has coefficient of z^r, 1<=r<q, equal to sum_{j=0}^{q-1} eta^j/(r+jq). This is nonzero because a rational polynomial of degree <=q-1 vanishing at eta must be a multiple of Phi_q, but these q coefficients are unequal. Thus H(z) is not in Q(eta). In particular it cannot equal a lower-layer critical value. This supplies cross distinctness independently for prime squares.

Consequently for actual n=q², every common above-degree odd-support prime lies among p with M_p>=1, and its common valuation is bounded by M_p. More generally this applies to any complementary conductor cut. The finite integer E=prod_{p>n}p^M_p is a sharp constant-independent upper bound on the above-degree part of gcd of the two integer norms. Finiteness: p with M_p>0 divides the nonzero integer cross-resultant after clearing denominators. Sharpness globally: pick local shifts attaining the maxima, impose sufficient finite congruence precision for the two valuations, and use CRT, avoiding integer zeros. No claim that the attaining shift is 1. In particular the actual common squarefree kernel above degree divides E. The theorem does not bound log E by o(q), and does not eliminate D=1.

## 2. Strict actual harmonic example

q=29, n=841 (768<=841<896), p=10093=12n+1 prime, z=4096 of order 841 mod p. Compute H(z^j) for 1<=j<841 using integer representatives of z^j mod p, modulo p². These are the Hensel-root values modulo p² since H'(X)=(X^n-1)/(X-1) vanishes mod p at every nonidentity root; replacing an integer representative by its p-adic lift changes H by a multiple of p². The complete list of cross-block collision disks mod p is:
| residue | lower (j,x,H mod p²) | upper (j,x,H mod p²) |
|---|---|---|
|2901|58,9551,7875441|838,4945,97622397|
|1713|145,647,60317481|277,1186,100871155|
|1125|493,4458,75466486|690,1182,63920094|
|685|783,3594,89868757|629,91,39979058|

Each disk contains precisely one lower and one upper point, and their mod-p² values differ. All other cross differences are p-units. The usual cross-index has valuation 4 (cyclotomic differences and L are units here), whereas M_p=1. This is a strict improvement at a genuine hard-quarter degree. At c=1 none of these disks is zero, so this is not a new actual nonsquare witness.

## 3. Exact local-square obstruction for constant-independent harmonic methods

At a split prime p>n odd, suppose a residue k of H contains exactly one point of each of two complementary blocks and no others. Put c0=-k mod p and let a,b be the two values (c0+H(z))/p mod p, computed with stationary evaluation modulo p². Let A0 be the product of all other H(z)-k mod p. For c=c0+pt the two norm valuations are exactly one iff t differs from -a,-b. Their product has normalized unit A0(t+a)(t+b). If n is an odd square, disc(c+H)=n prod_{z !=1,z^n=1}(c+H(z)) by the derivative and resultant formula, since the leading coefficient is 1/n and n(n-1)/2 is even. Hence the product's squareclass is the discriminant's.

If a=b, precisely p-1 choices of t give a local square when A0 is a square, and zero otherwise. If a!=b, the number is (p-2-chi(A0))/2: the map (t+a)/(t+b) runs bijectively over F_p minus {0,1} on the admissible t, and its quadratic character equals that of (t+a)(t+b). Thus even the exact harmonic critical-root geometry and exact paired valuation-one condition need not force a nonsquare unit.

Exact example q=5, n=25, p=151, z=148: k=87 contains j=6 (upper, x=125) and j=10 (lower, x=8), both H values 4466 mod 151². A0=16; c0=64; a=b=30. At c=64 both actual shifted norms have valuation one and normalized product unit 16*30², a square mod 151. All 150 admissible t give local-square discriminant. Independent example q=7, n=49, p=197, z=16: k=163 contains j=39 (upper,x=76,H=37396 mod p²) and j=42 (lower,x=36,H=14938); A0=152, a!=b; 98 admissible t give local squares, including c=231.

Both n=25,49 are in the hard quarter. For either example and any finite set of other primes with any prescribed finite precision, CRT allows c congruent to 1 at those primes and congruent to the certified shifted constant mod p². If exact original norm valuations and normalized units at the other primes are requested, increase the precision enough after clearing denominators (polynomial continuity and nonzero original norms). Thus this obstruction uses the *identical nonconstant harmonic coefficients and derivative*, not arbitrary integer norm models. It disproves only the auxiliary claim that the derivative, finite tests at other primes, and local paired odd valuations force local nonsquareness uniformly in the constant. It does not disprove any claim specific to the constant 1, does not establish a global square, and does not preserve exact valuations at the changed prime.

## 4. Verification and remaining work

Standalone standard-library Python 3.13.5 exact run: two full stationary residue tables and unit-count controls, strict 840-root example, 8100 finite truncated split-star controls PASS. Script transcribed from executed local checker; fresh checkout NOT RUN. Lean 4.36.0 now contains `Yamamura.Research.CriticalValueShiftEnvelope`: kernel-reduced exact strict hard-quarter parameters, collision root powers, strict envelope comparison, quadratic-pair root powers, normalized square-unit Euler certificate, local-square counts, and finite-control count. The ultrametric nearest-center equality, Frobenius-fixed residue descent, harmonic stationary evaluations, finite maximum attainment, CRT, and split-star maximum identity remain unformalized. Local verification: PASS exact standard-library Python replay (two full stationary residue tables and unit-count controls, strict 840-root example, 8100 finite truncated split-star controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No graph changes. Draft per AGENTS.md.

First formal goal: ultrametric nearest-center equality, followed by Frobenius-fixed residue descent in a finite unramified extension, finite maximum attainment and CRT. First remaining mathematical goal: prove an upper bound on the *actual* above-degree squarefree common support using the center formula at c=1, strong enough to contradict #301/#328's conditional lower bound, or force a nonsquare actual norm without assuming D>1. The formula does not itself give either estimate. #310/#312 spectral obstruction remains; #329/#330 are tower results and #331 excludes a growing small-prime witness cutoff. No general solution claimed.

Replay: python3 Yamamura/Research/check_critical_value_shift_envelope.py; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py.

## Lean ultrametric center input

`Yamamura.Research.UltrametricCenterInput` kernel-checks the first formal goal inputs: finite-depth nearest-center ultrametric transitivity and both strictness directions (depth failure propagates to the endpoint leg), the `ZMod p` Frobenius-fixed base layer, and characteristic-`p` Frobenius difference exactness. Registered as graph node `ultrametric-center-input`. The full shift-envelope valuation formula, Frobenius truncation depth, and CRT attainment assembly remain unformalized.
