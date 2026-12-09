# Exact actual-norm squareclass matrix and auxiliary-seed transfer obstruction

Refs #1 (target, exploration), #3/#24, #62/#73/#96, #141/#162/#164/#201. Primary role: mathematical research. No selected-route, target or graph change. Scope comment: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541976160.

## 1. Exact all-degree reduction (no band assumption)

For odd square n=s²>1, set L=lcm(1,...,n), A=L F_n and R_d=Res(Phi_d,A) for d>1 dividing n. These are the actual integral norms, not Phi_(2d)(2). All R_d are positive by complex conjugation, and nonzero since A reduces to a nonzero monomial mod 2. Because F'_n=(X^n-1)/(X-1) and n=1 mod 4,
    disc(F_n)=n L^(1-n) product R_d.
The rational prefactor is a square, so it is necessary and sufficient that the product R_d be nonsquare.

Here is an exact factorization-free criterion for every relation between the actual R_d. Initialize distinct integer bases R_d with masks e_d in F_2^k, where k=tau(n)-1; merge equal bases by XOR of masks. Whenever distinct bases a,b have g=gcd(a,b)>1, remove both and insert g with mask u+v, a/g with mask u and b/g with mask v (drop 1, merge repeats). This preserves the represented squareclasses in each column: [a]=[g]+[a/g] and similarly for b. The product of the distinct bases decreases by at least g, hence the procedure terminates. Drop perfect-square bases only after termination. Remaining bases are pairwise coprime nonsquares, so their squareclasses are linearly independent: in any selected nonempty subset, an odd-valuation prime of one base occurs in no other. Thus the remaining mask matrix M has exactly the same relation kernel as the original squareclass family. In particular:

- product R_d is nonsquare iff M * (1,...,1)^T != 0;
- all individual classes are independent iff rank(M)=k;
- maximal-index R_n is private in squareclass span iff its column is outside the span of lower columns; equivalently there is a linear combination of rows with coefficient 1 at n and 0 elsewhere.
- in particular R_n need not have a private rational prime for the third test to hold. For example masks corresponding to values 6 and 10 give independent classes even though they overlap at 2.

This reduces prime-square degrees to two columns, higher prime powers q^(2a) to 2a columns, and mixed squares to product(2a_i+1)-1 columns. It is an exact test, not a bound on complexity or a uniform nonvanishing proof. Pairwise gcd=1 and individual nonsquareness are sufficient but unnecessary. Even individual nonsquareness of all factors is not sufficient: 6,10,15 have rank two and square product.

## 2. Local character matrix and exact bridge from auxiliary primes

For every odd prime p define two F_2-valued characters on positive rational squareclasses:
    v_p(x) mod 2;    bit(Legendre(p^(-v_p(x)) x mod p,p)).
Both are homomorphisms, and their joint zero is exactly the local square condition. Evaluate both on each actual R_d; the resulting rows vanish on every true squareclass relation. Thus any row with odd sum certifies the actual discriminant nonsquare. Full column rank of these rows certifies independence, but is not required to certify the discriminant. This accounts for unit-character cancellation even when all valuations are even.

For p with ord_p(2)=2n, w=-2 has exact order n and p>n. Each R_d mod p is the product of A(w^j) over j with n/gcd(n,j)=d. For a nonidentity root a=w^j mod p and its unique p-adic nth-root lift z, A'(a)=L(1+a+...+a^(n-1))=0 mod p. Taylor therefore gives A(z)=A(a) mod p² for any integer representative a. If all the zero evaluations mod p are nonzero mod p², then v_p(R_d) is exactly the number of these zero evaluations at order d, and its unit mod p is the product of A(a)/p for those zero evaluations and A(a) for the others. This uses no band assumption, and explicitly includes all orders and both kinds of local squareclass character. This is an application of the stationary lift from #11/#73 to the auxiliary maximum-order primes. If a zero persists mod p², one needs further lifting, not the zero count alone.

The private primes of C_s=(2^(s²)+1)/3 from #141/#162/#164/#201 can provide rows of this matrix, but their auxiliary valuation masks are not the actual masks. There is no implication from rank in the auxiliary family to rank in the actual family by evaluating at these primes.

## 3. Exact counterexamples and positive control

Every degree below is an odd square in the hard third dyadic quarter (M<=n<2M and 3M/2<=n<7M/4, M a power of two).

n=49: C_7=43 * 4363953127297, both primes, orders 14 and 98 respectively. Exact integer R_7,R_49 are coprime nonsquares, with gcd(R_7 R_49,C_7)=1. At 43 the residues are (35,1), both squares. At 4363953127297 the residues are (1175167664548,4173659338783), signs (-,+). Both valuations are zero at both primes. Hence the complete auxiliary support gives rank 1 in the two-column actual matrix, and the maximum-index column is identically zero, whereas the true rank is 2. The maximum-order auxiliary prime nevertheless certifies nonsquareness via the lower factor only.

n=25: C_5=11*251*4051, all prime. Exact R_5,R_25 are coprime nonsquares, and gcd(R_5 R_25,C_5)=11. The two exact-order-50 primes give signs (+,-) but zero valuations; at 11 the lower factor has valuation 1. Here auxiliary support does certify full actual rank, illustrating why the rank has to be established rather than presumed.

n=441: order the columns as (3,7,9,21,49,63,147,441). The prime 3529 has ord_3529(2)=882 and v_3529(C_21)=1. The actual norm residues are (437,3006,66,2008,2777,1441,1955,745), all nonzero quadratic residues. Thus even an odd-valuation *maximal* primitive auxiliary prime may be locally square in every actual norm and in the discriminant. The prime 5419 has v_5419(C_21)=1 and signs (+,+,-,+,+,-,+,+), so the negative unit characters at orders 9 and 63 cancel. At 748819, also of auxiliary valuation one, signs (+,+,-,-,+,+,+,+) cancel at 9 and 21. All these evaluations are nonsingular.

Positive control: p=883, ord_p(2)=882 and v_p(C_21)=1. With w=-2 mod p, scanning all 440 nonidentity roots gives exactly one zero, j=404, a=780, of order 441. The integral representative satisfies A(a)/p=858 mod p (A(a) computed mod p²). Stationary lifting proves v_p(R_441)=1 and every lower factor has valuation zero, hence v_p(disc(F_441))=1. This is an actual maximum-index private-prime witness above the degree with no leading-band restriction. It is an independent certificate, not a claim of newly covered n.

For n=49 the actual/auxiliary gcd is one despite the existence of a private primitive auxiliary prime. For n=441 an auxiliary maximal primitive prime can give no information at all; another gives an actual odd valuation. Therefore any proposed pointwise transfer theorem must distinguish these primes by an additional property of the actual critical values. The prior auxiliary rank theorems are not refuted.

## 4. Reproduction and obligations

Standalone Python 3 / SymPy 1.14.0 replay: two full exact norm pairs, nine degree-prime character evaluations (including one singular split lift), independent split root products for applicable n=441 primes, synthetic gcd-free rank controls; PASS, 3.48 s / 133348 KiB. SymPy isprime is deterministic in the tested <2^64 range. The checker uses exact integer arithmetic and modular resultants, not a band scan.

    python3 Yamamura/Research/check_actual_auxiliary_squareclasses.py

Lean/lake/elan absent in this environment; cache, repository tests and verify.py NOT RUN. No formal or linked declarations. The gcd-splitting factorization and strict product-measure decrease are kernel-checked in `Yamamura.Research.GcdFreeSplitting`. First remaining formal goal: preservation of the full relation kernel, then actual norm character evaluation, stationary lifting and connection to the fixed target. Next:
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining mathematical obligation: prove for every hard square n that M times the all-one vector is nonzero (or construct a row of odd sum without computing full norms). The examples preclude a general guarantee based solely on odd valuation and maximal order in the auxiliary seed. In particular there is no universal claim about the existence of a private actual prime, and #73 already refutes universal isolation of odd primitive actual valuations. This is a partial result, not a full proof/refutation of Yamamura.
