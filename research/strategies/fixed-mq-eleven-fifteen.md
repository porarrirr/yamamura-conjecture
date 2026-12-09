# Complete fixed multipliers 11 and 15

Role: mathematical research; first-band unique-multiple arithmetic is Lean verified, while resultant/determinant reduction is not. Root #1, node target (exploration); complements #90 (m=9), #2 (local resultants), #54 (derivative). No target, graph or route changes. The claim below uses the published alternating-group containment, not yet formalized here.

## Claim

For each prime q, the discriminants of F_(11q) and F_(15q) are nonsquares in Q, hence their Galois groups are symmetric by the known containment. This is not a proof of the conjecture for unrestricted degrees.

## Exact reduction (including the union of exceptional prime sets)

Write G_n=1+X+...+X^(n-1), H_m=sum_(j=1)^m X^j/j, L_m=lcm(1,...,m). Set the integers

    X_m = Res(G_m,L_m H_m),   Y_m = L_m H_m(1).

Since F_n'=G_n is monic and F_n has leading coefficient 1/n, the usual discriminant identity is disc(F_n)=(-1)^(n(n-1)/2) n Res(G_n,F_n). For n=1 mod 4, and any nonzero rational c, the squareclass equals that of n Res(G_n,c F_n), since c^(n-1) is a square. For n outside this congruence class use the published Proposition 1, Cullinan–Gajek-Leonard, INTEGERS 25 (2025) #A39.

Let n=mq with q>m prime and n=1 mod 4. Then A=q F_n has coefficients integral at q and reduces to H_m(X^q). In F_q[X], G_n=(X-1)^(q-1) G_m^q, since X^(mq)-1=(X^m-1)^q. Because the coefficients of H_m are in F_q, H_m(X^q)=H_m(X)^q. Thus

    Res(G_n,A) mod q =
        H_m(1)^(q(q-1)) Res(G_m,H_m)^(q^2).

If q does not divide X_m Y_m, this is a nonzero unit, so v_q(n Res(G_n,A))=1. This gives a sufficient condition without any assertion of necessity at singular primes. Note that the literal conjunction in the paper's definition of E_m cannot be used to remove primes dividing just one of X_m,Y_m: its worked table uses the union. The direct calculation above uses the conservative union, and does not rely on this notational discrepancy.

## Exact certificates

The standard-library Python script Yamamura/Research/fixed_mq_certificates.py constructs the multiplication matrix in Z[X]/G_m using X^m=1 and X^(m-1)=-sum_(i=0)^(m-2) X^i, and evaluates its determinant by fraction-free Bareiss elimination. The integer X_m is this determinant because G_m is monic. It verifies the factorizations below, not merely probable primality.

    X_11 = 683 * 152204631679 * 442897882861745106867905569451
    Y_11 = 97 * 863

    X_15 = 19 * 31 * 61^2 * 241 * 81701 * 58507483 * 5384925781
           * 2720190787416872436200766005701 * 2545023458820071
    Y_15 = 29 * 41233

Primality proof: for N<10^6 use trial division to isqrt(N). Otherwise use the supplied complete factorization of N-1 (recursively certified). For each distinct prime r dividing N-1 the script finds an integer a with a^(N-1)=1 modulo N and gcd(a^((N-1)/r)-1,N)=1. For any prime l dividing N, the order of a mod l then contains the full r-primary part of N-1. Hence N-1 divides l-1, forcing l>=N, so N is prime. No unproved primality oracle enters the replay.

For m=11 and 15 the congruence n=1 mod 4 requires q=3 mod 4. The complete exceptional lists with q>m are respectively
    683, 863, 152204631679, 442897882861745106867905569451
    19, 31, 58507483, 2545023458820071.
The small prime lists q<=m in the target residue class are {3,7,11} for m=11 (11^2 included), and {3,7,11} for m=15.

To certify each, take an odd auxiliary prime p and Q=p^e with Q<=n<2Q. Then Q F_n is p-integral and reduces to X^Q because Q is the unique positive multiple of Q at most n. Thus Res(G_n,Q F_n) mod p=1: the product of the roots of the monic G_n is 1 for odd n. Consequently if n mod p is a nonzero quadratic nonresidue then the discriminant is not a rational square. The script checks these first-band hypotheses and Euler's criterion exactly for the following pairs (n,p):

    (33,5), (77,43), (7513,19), (9493,17),
    (1674250948469,3), (4871876711479196175546961263961,41),
    (45,23), (105,61), (165,83), (285,149), (465,7),
    (877612245,149), (38175351882301065,43).

For n=121 (square, so first-band nonresidue impossible) use p=13 and Q=13. Reduction of Q F_n is sum_(j=1)^9 j^(-1) X^(13j) over F_13. The multiplication determinant mod 13 equals 7, and n times the determinant is 2 mod 13, a nonresidue. The script constructs the full 120-dimensional matrix and independently performs modular Gaussian elimination.

The proof covers every prime q in both families: all unlisted q are either outside n=1 mod 4 or excluded by the nonsingular q-adic criterion. No search bound on q is assumed.

## Verification and handoff

Python 3.13.5, standard library only: `python3 Yamamura/Research/fixed_mq_certificates.py` passed locally (0.79 s, peak RSS 96140 KiB). Exact coverage: two norm determinants, two harmonic numerators, all their prime factors and 16 recursive Lucas nodes, 13 first-band certificates and one 120-dimensional modular determinant. Initial witness for n=77 was not in the required band and was replaced by p=43 after the assertion caught it. Exploratory factorization used SymPy ECM; the final verifier requires no SymPy. For m=13 the exact norm was obtained but factorization of the 63-digit composite remained incomplete after ECM at B1=50000, B2=500000, 60 curves; no complete claim for that family.

Lean/lake/elan unavailable; Lean compilation, cache, repo unit tests and verifier NOT RUN. The first-band unique-positive-multiple arithmetic used in the reduction `QF_n=X^Q` is kernel-checked in `Yamamura.Research.PowerBandMultiples`. First remaining formal goals: discriminant/resultant identity, monic quotient multiplication determinant and coefficient reduction modulo p, then the Lucas certificate and exact modular computations. Next command on a Lean-equipped checkout: `lake exe cache get`, then `python3 Yamamura/Research/fixed_mq_certificates.py`, `python3 -m unittest discover -s tests`, and `python3 scripts/verify.py`. Formal declarations/links not claimed. Remaining mathematical obligation: unrestricted odd-square degrees and arbitrary composite nonsquare n not in the covered families. The finite-exception method does not give uniform control as m grows.

References: Cullinan–Gajek-Leonard, https://math.colgate.edu/~integers/z39/z39.pdf (2025), equations (2),(6), Proposition 1, Theorem 5 and examples.