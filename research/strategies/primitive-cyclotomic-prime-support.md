# Primitive cyclotomic prime support (candidate, target/exploration)

Refs #1, #2, #3, #14, #24, #25. Primary role: mathematical research. This studies prime *divisors* of global integer norms, not local nonsquare units. No route/target changes.

Put L=lcm(1,...,n), A=L F_n, and R_d(n)=Res(Φ_d,A) for d>1 dividing odd n. These are positive integers: if z^n=1, z≠1, integrate along the radius to obtain
F_n(z)=1+∫_0^1 (1-r^n) z/(1-rz) dr.
For c=Re(z), Re(z/(1-rz))=(c-r)/(1-2rc+r²)≥-1/(1+r) (multiply through, or differentiate in c). Hence Re F_n(z)>1-log 2. For n≥3, L≥6 and |A(z)|>1, so R_d(n)>1 by conjugate pairing. The discriminant formula is
disc(F_n)=(-1)^{n(n-1)/2} n L^{-(n-1)} ∏_{d|n,d>1} R_d(n).
In particular for n=q^{2k} with q odd prime it is square iff the product of the 2k positive integer norms is square.

## Lemma 1: residue-degree obstruction
For p prime, p∤d, let f=ord_d(p). Every irreducible factor of Φ_d mod p has degree f, because primitive d-th roots form Frobenius orbits of precisely this length; Φ_d is separable. This factor-degree statement is kernel-checked in `Yamamura.Research.CyclotomicFactorDegree`. In the unramified local factors of Q_p[X]/Φ_d, the valuation of the norm of A is f times its integral valuation. Thus f divides v_p(R_d(n)), including at p>n.

If p≤n, write e=floor(log_p n)≥1, m=floor(n/p^e)<p. Mod p, A=(L/p^e) H_m(X^{p^e}), where H_m=∑_{j=1}^m X^j/j over F_p and L/p^e is a unit. For p∤d, the zeros of this polynomial agree with H_m since H_m(X^{p^e})=H_m(X)^{p^e}. Therefore
p | R_d(n) iff gcd(Φ_d mod p,H_m) has positive degree;
in particular p | R_d(n) implies f≤m≤n/p and m< p.
If f is even, its contribution to the squarefree part is trivial. Note: this does not assert that the norm is a local square unit at such p.

## Lemma 2: prime-power primitive part
Let n=q^a (q odd prime, a≥1) and d=n. The prime q never divides R_n(n): A mod q is a nonzero monomial, whereas Φ_n mod q is a power of X−1. For p≠q let b=ord_q(p) and t=v_q(p^b−1)=v_q(p^{q−1}−1). LTE yields f=ord_{q^a}(p)=b q^{max(0,a−t)}. If p≤n divides R_n(n), necessarily b≥3:
- b=1: p≡1 mod q^t. For t≥a this forces p>n. Otherwise p>q^t gives n/p<q^{a−t}=f.
- b=2: p≡−1 mod q^t, p≥q^t−1. If t<a then 2p>q^t, so n/p<2q^{a−t}=f. If t≥a then p≥n−1, n/p<2=f for n≥3.
Both contradict Lemma 1.

For a=2k, m<q^k: for p≤q^k use m<p; otherwise m≤n/p<q^k. Consequently p≤n dividing the primitive norm implies t≥k+1:
    p^{q−1}≡1 mod q^{k+1}.
For odd valuation, b must additionally be odd (and ≥3), and b q^{max(0,2k−t)}≤m. When a=2 the only possible small primes are the unique Teichmüller lifts p=r^q mod q² of 1≤r<q, with 3≤b≤m. This converts a scan over all p≤q² into at most q−1 exact candidates.

Corollary A: for any q with q−1 a power of 2, all primes ≤n have even valuation in R_n(n), and all odd-valuation primes are >n and ≡1 mod q. Proof: odd f forces b=1, excluded by Lemma 2; q is a unit. Thus the primitive squarefree kernel is supported above the degree.

Corollary B: for q=3 and every a≥1, R_n(n) is coprime to n! (all b∈{1,2}, and q excluded). Since R_n(n)>1, it has a prime divisor >n. This still does NOT establish an odd valuation or exclude cancellation with lower cyclotomic norms.

## Computation
Run python3 Yamamura/Research/check_primitive_prime_support.py (Python 3.13.5, SymPy 1.14.0). Modular gcd scan: 775 prime pairs, odd q<24 and q^a≤1000; exact resultant comparisons at 11 degrees, 306 valuations up to 4n. Exhaustive prime-square primitive support scan for all odd primes q<1000: enumerate all 6662 prime Teichmüller lifts (q,p), 74 meet f≤m; check gcd with X^(q²)−1 minus the degree of gcd with X^q−1 by modular powering. Zero singular candidates. Hence, subject to the algebraic reduction, R_(q²)(q²) is coprime to (q²)! for this finite range, including q=997; not claimed generally. The gcds are separable for p≠q, so degree difference exactly counts primitive roots. An additional exact positive control at n=81 has v_163(R_3,R_9,R_27,R_81)=(0,0,0,1) and v_25111=(0,0,0,1), giving two genuinely large-prime discriminant witnesses, not merely unit tests. A prime divisor >n alone is insufficient: a norm can be a square.

## Remaining obstacle and next step
For square prime-power n, find an odd-valuation prime in the primitive norm that has even total valuation in all lower norms; or find a global obstruction to the entire product being square. Neither positivity nor small-prime exclusion implies such a prime exists. Investigate gcd of primitive and imprimitive norms at p>n and whether a primitive odd valuation can be guaranteed, rather than extrapolating finite scans. The cyclotomic factor-degree statement is now formalized. First remaining formal goal: the normalization congruence and gcd-degree bound, then the elementary LTE inequalities. Norm valuation divisibility is a separate formal goal.

Lean 4.36.0/lake/elan unavailable; git clone/ls-remote DNS failed. Lean/cache/harness/verify.py NOT RUN. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. The factor-degree declaration is formal; normalization, gcd bounds and valuation divisibility remain unlinked candidates.
