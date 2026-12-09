# Odd-order half-shift Jacobi pools

Refs #1 (target, exploration), #151, #92, #189, #190, #191, #194. Primary role: mathematical research. Candidate proof, not Lean-verified. This complements #190's even-order factors of 2^d+1; it uses odd-order factors of 2^d-1, with both signs of the half shift.

## 1. Exact Jacobi identity

Let n be a positive odd integer, d>=3 odd, and suppose d divides 2n+eps, eps in {-1,+1}. Put d=2k+1, a=2^k, B=2^d-1=2a^2-1. Then

    J_eps(n,d) = (3(2^n+1)/B) = +1 if d=3, and -1 if d>=5,

where parentheses denote the Jacobi symbol (not a fraction). Indeed gcd(2,B)=1 and 2^d=1 modulo B. For eps=-1, 2n=1 mod d, so 2^n=2a mod B. For eps=+1, 2n=-1 mod d, so 2^n=a mod B. Also B=7 mod12 and (3/B)=-1. For k>=2, both a+1 and 2a+1 are 1 mod4. Quadratic reciprocity and

    B=(a+1)(2a-2)+1
    2B=(2a+1)(2a-1)-1

give ( (a+1)/B )=1 and ( (2a+1)/B )=(-2/(2a+1))=1 (2a+1=1 mod8). For k=1, direct evaluation gives +1 in both cases. All symbols are nonzero: a and 2a are powers of 2 and their odd-order roots cannot equal -1 at any prime dividing B; 3 does not divide B.

## 2. Cyclotomic extraction and candidate counts

Now n=s^2>1 with s odd. Define D_-=2n-1, D_+=2n+1. They are coprime, both odd, and 3 does not divide D_-. Let R(D) consist of:
- every nontrivial squarefree divisor r of the product of distinct primes >=5 dividing D;
- additionally, if 9 divides D, every r=9t with t a squarefree divisor of that same product (including t=1).

For each r in R(D_eps), the Jacobi symbol

    (3(2^n+1)/Phi_r(2)) = -1.

To see this, apply Mobius inversion to 2^d-1=prod_{j|d} Phi_j(2) and the identity in section 1, taking the symbol with denominator 1 to be +1. For r squarefree, 3∤r, the 2^omega(r)-1 nontrivial divisors all have sign -1. For r=9t, the only divisors d contributing have v_3(d)=1 or 2. Their paired signs cancel except at d=3,9 (t-divisor 1), where the ratio is -1. These arguments use the multiplicativity of Jacobi symbols and nonvanishing, so inverses equal the signs themselves.

Consequently at least one odd-multiplicity prime divisor p of Phi_r(2) satisfies (3(2^n+1)/p)=-1. Unless a nonprimitive factor accounts for the negative sign, this p has ord_p(2)=r. Here is the precise exceptional-index accounting. If an odd prime P divides Phi_r(2) but f=ord_P(2) is different from r, then r=f P^a with a>=1 and v_P(Phi_r(2))=1. This follows by applying LTE v_P(2^(fu)-1)=v_P(2^f-1)+v_P(u) in the Mobius formula: if f does not divide r no term contributes; otherwise, writing r=fh, the sum over u|h of mu(h/u) times this expression is nonzero for h>1 precisely when h is a power of P. Since f divides P-1, P is the largest prime factor of r. For our R(D), P cannot be 3 (ord_3(2)=2 is even), and v_P(r)=1, so r=P ord_P(2). Thus each P|D with P>=5 can spoil at most one r, and only if P ord_P(2) belongs to R(D). Different r give different primitive primes. Single prime indices r>=5, and r=9, are never spoiled.

Write w=omega(D excluding 3), E(D)=#{P>=5 prime dividing D : P ord_P(2) in R(D)}. A lower bound on the number of distinct primitive negative-character primes is

    max(w + [9|D], |R(D)|-E(D)).

If 9 does not divide D, E(D)<=max(0,w-1), and |R(D)|=2^w-1. If 9 divides D, E(D)<=w and |R(D)|=2^(w+1)-1. In the plus case any P=3 mod8 has even order (2 is a quadratic nonresidue), so cannot spoil an index. D_- always has w>=1; D_+ either has w>=1 or is a power of 3 with exponent>=2. Thus both signs supply at least one primitive candidate for every odd square n>1. The two pools are disjoint since gcd(D_-,D_+)=1. They are also disjoint as prime sets from #190's primitive even-order pool. This does not assert disjoint degree coverage from any earlier PR.

## 3. Exact second-band transfer, including ramification

If a candidate p satisfies 2p^e<=n<3p^e with e>=1, it is a local nonsquare witness. Indeed p>=7 (odd order r>1, p≠3), and e is the largest exponent with p^e<=n. Set G=1+X+...+X^(n-1), A=p^e F_n, which is p-integral. Reduction gives A=(X^(p^e)+X^(2p^e)/2) modulo p. For each nth root z counted with multiplicities, the Frobenius identity and the resultant of X+2 with G imply

    Res(G,A) = 2^(-(n-1)) (2^n+1)/3 mod p.

This identity remains valid when p|n: one can either use the monic resultant product with multiplicities over the algebraic closure or observe that Frobenius permutes the roots with multiplicities. The product of the G-roots is 1 because n is odd; G(-2)=(2^n+1)/3. The reduction is nonzero because ord_p(2) is odd. The factor 2^(-(n-1)) is a square. Thus Res(G,A) is a nonsquare unit (multiplication by 9 does not change a squareclass). Using F_n'=G and the leading coefficient 1/n,

    disc(F_n)=(-1)^(n(n-1)/2) n Res(G,F_n)
             = n p^(-e(n-1)) Res(G,A)

for n=s^2 odd. All external factors are squares in Q_p, including n if p|n. Therefore the rational discriminant is nonsquare. The Galois conclusion additionally uses the published alternating containment and its separate formalization.

## 4. Exact limitations and experiments

Example n=49: p=23, e=1, ord_23(2)=11 divides 2n+1=99. The Euler test is 3(2^49+1)=7 mod23 and 7^11=-1 mod23. It is in the hard dyadic quarter, and is a different witness from #190's possible even-order witnesses. This does not claim new degree coverage beyond the existing finite searches.

The pool is not pointwise complete. At n=441 (hard quarter: 384<=441<448), the p>=5 prime powers in band two give p in {13,149,151,157,163,167,173,179,181,191,193,197,199,211}; their odd orders are 15,83,95,99 at p=151,167,191,199 respectively. None of these orders divides 881 or 883. But p=13,e=2 is an actual second-band witness, since the Euler test is -1. At n=25 the only p>=5 band prime is 11, of even order 10 and singular character 0. These are counterexamples to this auxiliary pointwise strategy, not to Yamamura.

Exact local replay (Python 3.13.5, SymPy 1.14.0):
python3 Yamamura/Research/check_odd_order_half_shift.py 100001 100000

Checks: 1000 Jacobi identities, 192 cyclotomic signs, 19 complete small-index factorizations with factor primality checks by SymPy, 2 full modular resultants. All primes 7<=p<=100000, all e with 2p^e<=100001^2, and odd roots 3<=s<=100001 were searched via exact modular square-root enumeration and Euler tests, without restricting the order to R(D) (a relaxed pool). Minus: 1371 roots; plus: 5714; both: 96; union: 6989; hard-quarter union: 971. The scan does not claim to find all witnesses for p>100000 or prove any asymptotic. Time 1.40 s, peak RSS 131000 KiB. Small explicit counterexamples were also checked separately by exact prime-power enumeration.

## 5. Handoff

Candidate only. Lean/Lake/Elan unavailable in this execution environment; git ls-remote failed with "Could not resolve host: github.com". Repository cache, tests and verifier not run. The algebra helper in OddOrderHalfShift.lean is uncompiled. First unresolved formal goal is the Jacobi identity of section 1 using quadratic reciprocity, then the Mobius/LTE extraction and the band-two bridge #151. First unresolved mathematical goal: guarantee an admissible negative prime from these or other pools for every remaining odd square, or find a different global argument. The exact n=441 obstruction rules out relying solely on these half-shift pools, even when the band-two criterion itself succeeds.

Next commands: lake exe cache get; lake env lean Yamamura/Research/OddOrderHalfShift.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.
No Target, proof graph, selected route or verifier changes.
