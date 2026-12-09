# Primitive inversion at repeated prime-power orders, arbitrary shifts

Refs #1 (target/exploration), #151, #168, #198, #201, #204. Primary role: mathematical research. This is a candidate, not a formal declaration or pointwise coverage theorem.

## Exact claim

Let k>=3 be an integer (not necessarily odd), q>=5 prime, a>=2, d=q^a, and assume q=-1 mod lcm(k,2). Put P=Phi_(2d)(2)=(2^d+1)/(2^(d/q)+1). For every positive odd n with n=+k or -k mod d,

    Jacobi(3(2^n+1), P) = -1.

Every prime divisor of P has exact multiplicative order 2d for 2. Consequently there is a prime p of odd valuation in P with Legendre(3(2^n+1),p)=-1. If n is an odd square and additionally 2p^e<=n<3p^e, e>=1, p does not divide n, the Band 2 criterion of #151 proves nonsquareness of disc(F_n). This extends the shifts k=3,4 of #201/#198 to all k>=3 with an elementary uniform congruence condition and both signs; it is not a claim that general Jacobi evaluation was absent from #198.

## Proof

Set A=3(2^k-(-1)^k)>0. Since d/q>=5, P is 1 modulo 8. Put x=2^(d/q). The alternating geometric sum P=x^(q-1)-x^(q-2)+...-x+1 is 3-2q modulo 12 (x=8 mod 12). In particular if q=2 mod 3, (3/P)=-1.

For any prime p|P, p is odd and not 3 (P=1 or 5 mod 12). Also p cannot be q: x=2 mod q, and P=(x+1)^(q-1) mod q by Frobenius, hence P=1 mod q. If x=-1 mod p then P=q mod p, impossible. Otherwise x^q=-1 mod p, x!=-1, so 2 has order exactly 2q^a mod p. As d>k (k<=q+1<q^2), gcd(A,P)=1.

Write A=3^v B, gcd(B,3)=1. LTE gives v=2+v_3(k). The congruence 2^k=(-1)^k mod B implies 2^lcm(k,2)=1 mod B. The exponents d and d/q are opposite signs of 1 modulo lcm(k,2). Their corresponding sums 2^d+1 and 2^(d/q)+1 reduce to 3 and 3/2 in some order modulo B; both are units. Thus P=2 or 1/2 mod B. Quadratic reciprocity (P=1 mod 4) gives (B/P)=(P/B)=(2/B). If v is odd, 3|k and q=-1 mod 3; then (3/P)=-1=(2/3). If v is even its contribution is trivial. Therefore (A/P)=(2/A)=-1, since A=3 or 5 mod 8 for k>=3. The argument also applies B=1, with Jacobi symbol of denominator 1 equal to 1.

For each p|P and n odd, if n=k mod d then 2^n=(-1)^(1-k)2^k mod p, giving 3(2^n+1)=(-1)^(k+1)A mod p. If n=-k mod d it gives 3(2^n+1)=2^(-k) A mod p. The supplementary Jacobi symbols (-1/P)=(2/P)=1 imply the asserted symbol in both cases. Expanding the Jacobi symbol into prime factors gives the odd-valuation negative-character factor. The exact order gives p>=2d+1. No individual sign equality between A and 3(2^n+1) is asserted: the multiplier may be a nonsquare at an individual p, although its aggregate symbol is +1.

## Infinite hard-quarter families

Fix q,k,a and a sign sigma such that sigma*k has a square root r modulo d (e.g. q=29,k=5,a=2 and either sign). Pick the negative prime p for this residue of n; its symbol is constant on odd n=s^2 with s=r mod d. Since p>d and gcd(p,d)=1, impose s odd and s=1 mod p together with s=r mod d by CRT. There are infinitely many e such that the fractional part of log_2((5/2)p^e) lies strictly inside (log_2(3/2),log_2(7/4)), in a fixed compact subinterval, by irrationality of log_2(p) and density of irrational rotations. For these e, an interval of length c*p^e around (5/2)p^e (fixed c>0 sufficiently small) lies in both Band 2 and the hard dyadic quarter. The interval of square roots has length tending to infinity, so contains a root in the prescribed CRT class. The result supplies infinitely many degrees in the hard quarter, not all of them.

## Exact examples and controls

The companion script checks 288 signed Jacobi identities (primes 5..101, a=2 and a=3 for q<=19, all permitted k), and seven hard-quarter witnesses using exact modular exponentiation, primality tests and Legendre symbols. In particular (q,k,a,p,e,s)=(47,8,2,618521,1,1255) gives n=1575025; and (29,5,2,114377,2,162701) gives n=26471615401. These examples are not asserted to be new coverage relative to every prior PR.

The restriction is not pointwise sufficient: n=841 in the hard quarter has no admissible prime from this construction, even with k=3,4 allowed and both signs. See research/failures/primitive-inversion-admissibility.md. Thus the missing step is not simply a Jacobi sign: it is a guaranteed prime-power band intersection, or an alternative witness method. No target counterexample.

## Verification and handoff

Local Python 3.13.5 / SymPy 1.14.0: PASS, 288 signed Jacobi identities, 7 hard-quarter witness checks and exact n=841 obstruction, 1.32 s / 128644 KiB peak RSS. Script replay: python3 Yamamura/Research/check_primitive_inversion.py. Initial expected obstruction list omitted (11,121,6); corrected after exact enumeration; no eligible primes for that index. Full resultants not computed here; transfer uses #151. Lean/lake/elan unavailable; git ls-remote failed DNS; cache, repository unit tests and verifier NOT RUN. The odd-length alternating geometric sum modulo 12 is kernel-checked in `Yamamura.Research.AlternatingCyclotomicMod12`. First remaining formal goal: the primitive-order lemma, then LTE, Jacobi reciprocity and the #151 bridge. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No Target, Result, graph or route change.
