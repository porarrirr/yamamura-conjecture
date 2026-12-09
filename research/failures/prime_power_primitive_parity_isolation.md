# Prime-power primitive parity isolation is false (target, exploration)

Refs #1, #53, #62, #69, #70. Primary role: refutation research. This refutes the proposed strengthening of primitive parity isolation to even prime-power degrees; it does not refute Yamamura's conjecture. #62 had examples for general odd squares but explicitly left the prime-power case open. #70's exact small-degree result remains valid.

## Exact claim refuted

Let n=q^(2k) for an odd prime q and k>=1, L=lcm(1,...,n), A=L F_n. Put R_d=Res(Phi_d,A) for d|n, d>1. The universal implication

    p>n prime, v_p(R_n) odd ==> v_p(product_{1<d<n,d|n} R_d) even

is false even for completely split p (p=1 mod n). The stronger assertion that the primitive and imprimitive factors have disjoint prime support above n is also false.

## Counterexample and proof

n=7^6=117649, p=1411789=12n+1, w=531441 mod p. Trial division through floor(sqrt(p)) proves primality. The modular power checks w^n=1 and w^(n/7)!=1 prove w has order n.

The complete list of nonidentity nth roots with F_n(w^j)=0 mod p is:

| j | w^j mod p | order | F_n(w^j)/p mod p (integer representative, evaluated modulo p^2) |
|---|---:|---:|---:|
| 95197 | 1076633 | 117649 | 474083 |
| 96537 | 920377 | 16807 | 777654 |

Here p>n ensures the coefficients are p-integral and p does not divide L. Each simple root of X^n-1 mod p lifts uniquely to a p-adic nth root z. For j!=0 we have F_n'(w^j)=G_n(w^j)=0 mod p. Thus for any integral representative a of w^j, z=a mod p and the polynomial Taylor expansion gives F_n(z)=F_n(a) mod p^2. Both displayed nonzero normalized values prove that the respective factors have valuation exactly one; all other nonidentity roots give valuation zero. Therefore v_p(R_117649)=1, v_p(R_16807)=1 and v_p(R_7^i)=0 for the other proper nontrivial divisors 7^i. Here R_7^i means R_(7^i). Since n=1 mod4, disc(F_n)=n product_{z^n=1,z!=1}F_n(z); hence v_p(disc(F_n))=2. In fact the normalized unit disc(F_n)/p^2 is 249865 mod p and its Euler criterion is p-1. The discriminant remains nonsquare in Q_p, so this is specifically a failure of parity isolation, not a failed local witness or a global counterexample.

## Exhaustive finite search and independent replay

Enumerated all 184 n=q^(2k)<=1000000 (q odd prime), and all primes p<=100000000 of the form p=1 mod n, p>n. These are exactly p=1+2tn for positive integer t because n and p are odd. 1,708,161 degree-prime pairs; eight pairs had a nonidentity imprimitive zero; one pair had both types of zeros; one exact odd/odd collision; zero unresolved p^2 cases among collisions. This is finite coverage only; no claim of uniqueness beyond the rectangle.

The C++ scanner first folds the coefficients into length d=n/q, evaluates on the d-th roots by a radix-q transform, then evaluates all n roots only if an imprimitive zero is found. Inverse residues mod p use the elementary inverse recurrence; mod p^2 use Newton inversion followed by Horner evaluation at the integer representative. The independent Python certificate uses a different decimation-in-frequency transform, direct modular inverses, and direct Horner evaluation modulo p^2. To justify the independent transform, write N=qd and a polynomial A(X)=sum_{j<d} X^j sum_{h<q} a_(j+hd) X^(hd). For x=w^(r+qt), x^d=w^(rd). Then A(w^(r+qt)) is the length-d transform with root w^q of coefficients w^(rj) sum_{h<q} a_(j+hd) w^(rdh). This is an exact identity in F_p; recursion ends at length one. All 117648 nonidentity roots, both p^2 lifts, and 15 direct Horner spot checks passed. No floating point arithmetic or probabilistic primality test is used.

Commands (GCC 14.2.0, Python 3.13.5):
    g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/prime_power_collision_scan.cpp -o /tmp/power_collision
    /tmp/power_collision 100000000 1000000
    python3 Yamamura/Research/prime_power_collision_certificate.py

Measured scanner 20.33 s / 21776 KiB peak RSS; independent certificate 2.08 s / 111748 KiB. Smaller benchmark (5000000,100000): 74 degrees, 103086 pairs, six lower hits, no collision, 0.54 s / 3144 KiB.

## Remaining mathematical and formal obligations

The collision is in the square-degree class, so future prime-power proof routes must either find a private odd-valuation prime or account for the normalized local unit / global squareclass; merely finding an odd primitive valuation is insufficient. The new example does not disprove the weaker existential claim that some private prime always exists. It is consistent with #69's congruence restriction (p=1 mod n). A next targeted experiment is to search for odd/odd collisions whose normalized unit is a square, and to compare the squarefree parts of primitive/imprimitive norms without factoring.

Lean/lake/elan absent, git ls-remote failed DNS. Lean 4.36.0, cache, repo unit tests and verifier NOT RUN. The stationary Taylor congruence is kernel-checked in `Yamamura.Research.StationaryTaylorCongruence`. First remaining formal goal: the explicit finite-field transform identity and checked evaluation certificate (or a kernel-checked polynomial gcd certificate of degree two). Next command on a Lean-equipped checkout:
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
No formal declarations or linked proof-graph dependencies are claimed. Target, Result, active_route and graph unchanged.
