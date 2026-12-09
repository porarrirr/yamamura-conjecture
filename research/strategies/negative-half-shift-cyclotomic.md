# Negative half-shift cyclotomic witnesses

Role: mathematical research. Refs #1 (target/exploration), #92/#151 (second-band bridge), #177/#186/#188 (other primitive orders). Scope comment: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541330948. Candidate only; no Target, Result, active route or graph changes.

## Exact character identity

Write a=-2, U_j=(1-a^j)/3 for j>=0, C_d=(1+2^d)/3 for odd d>=1. For every odd d>=3 and positive integer n with d|2n+1,

    Jacobi(U_n,C_d) = +1 if d=3, and -1 if d>=5.

Proof: put k=(d-1)/2 and u=U_k. Since d=2k+1,

    C_d = (1+2(1-3u)^2)/3 = 1-4u+6u^2.

Thus gcd(u,C_d)=1 and C_d=1 mod |u|. For every prime p|C_d other than 3, a^d=1 mod p, so U_n=U_k mod p. If 3|C_d, LTE v_3(2^d+1)=1+v_3(d) implies 3|d, and U_n=n=k=1 mod3 since a=1 mod3 and U_j is a geometric sum. This proves equality of the Jacobi symbols for U_n and u (including at 3). For d=3, u=1. For d>=5, C_d=3 mod4 and u=3 mod4 because k>=2. If u>0, quadratic reciprocity gives (u/C_d)=-(C_d/u)=-1. If u<0, |u|=1 mod4 and (-1/C_d)=-1, so (-|u|/C_d)=-(C_d/|u|)=-1; denominator 1 is allowed. This is an exact identity, not a statistical heuristic.

In particular (U_n/C_(2n+1))=-1 for every n>=2. Some prime factor of C_(2n+1) is a nonzero negative-character candidate, but its size is not controlled.

## Primitive candidates and exponential count

Let n=s^2>1, s odd. Let R be the squarefree product of primes other than 3 dividing 2n+1; let w=omega(R). Consider the distinct order indices
  - squarefree r>1 dividing R;
  - r=9d with d|R, when 9|2n+1.

For EVERY such r, Jacobi(U_n,Phi_r(-2))=-1. Indeed Phi_r(-2)=product_{d|r} C_d^mu(r/d) for odd r>1. All C_d used are coprime to U_n by the preceding identity (C_1=1). Jacobi is multiplicative and values +/-1 are their own inverses; the identity for an integer quotient follows by multiplying through denominators. For squarefree r coprime to 3 there are 2^omega(r)-1 negative terms, an odd count. For r=9d with d squarefree and coprime to 3, the contributing indices are 9e and 3e for e|d; their negative signs cancel in pairs except e=1, where C_9 is negative and C_3 positive.

Each negative symbol forces at least one odd-multiplicity prime p with (U_n/p)=-1. Standard order lemma: for p|Phi_r(a) and p not dividing a, either ord_p(a)=r or r=ord_p(a)*p^j with j>=1. To see this, write r=p^j t with p not dividing t. For j=0 the factors of X^t-1 are separable; for j>0 the identity Phi_(p^j t)(X)=Phi_t(X^(p^j))/Phi_t(X^(p^(j-1))) reduces to Phi_t(X)^phi(p^j) mod p, and separability gives the order t. For p=3, ord_3(-2)=1 and U_n=1 mod3 if 3 divides r, so it can never be a negative-character prime. For a nonprimitive negative p other than 3, p divides R and appears to exponent one in r; consequently r=p*ord_p(-2). Each p in R can spoil at most one index across both families. In the squarefree-only family the smallest prime of R cannot spoil an index: ord_p(-2)>1 divides p-1, and cannot have any prime divisor in R smaller than p. All prime indices r>=5 have a primitive candidate, because ord_r(-2)=1 would force r=3. At r=9 the only nonprimitive prime is 3, and Phi_9(-2)=57=3*19 supplies p=19.

Consequently there are at least max(w,2^w-w) distinct primitive negative-character candidates when w>=1 (squarefree-only count 2^w-1 minus at most w-1), and at least 2^(w+1)-1-w when 9 divides 2n+1. Distinct orders imply distinct primes. If w=0, 2n+1=3^a>3 implies 9 divides it, so there is ALWAYS at least one primitive negative candidate. This is a candidate-prime existence theorem for every odd square, not a pointwise admissibility theorem.

## Discriminant transfer, including ramification

If one of these candidates satisfies 2p^e<=n<3p^e for some e>=1, it is a witness. Set q=p^e and H=1+X+...+X^(n-1)=F_n'. Reduction of q F_n modulo p is X^q+(1/2)X^(2q) since p>=5 and n<pq. As H is monic, resultant reduction is valid even if p|n. Frobenius and multiplicativity give Res(H,qF_n)=2^(-(n-1)) U_n mod p. This is nonzero and nonsquare; D_n=n Res(H,F_n) for n=1 mod4, and n and q^(n-1) are rational squares. Hence D_n is nonsquare. The published alternating containment then implies S_n; its Lean connection remains outstanding.

For a fixed primitive p and order r with an odd square solution to 2s^2+1=0 mod r, a fixed odd solution class modulo 2r meets [sqrt(2p^e),sqrt(3p^e)) for all large e. This gives infinitely many admissible square degrees. Moreover e log_2 p is irrational-rotation dense modulo 1, so infinitely many e place 2p^e strictly inside the hard dyadic third quarter with a fixed positive margin; a progression square immediately above 2p^e remains in that quarter for large e. No pointwise guarantee follows.

## Exact replay and scope

python3 Yamamura/Research/check_negative_half_shift.py

Python 3.13.5, SymPy 1.14.0. Local replay PASS, 600 Jacobi identities for d=3..401 odd, 93 cyclotomic symbols (squarefree d<=151 coprime to 3, and r=9d), 20 primitive negative order-prime pairs from r=9 and primes 5<=r<75, 425 admissible (n,r,p,e) tuples for odd roots 3<=s<20000 against those pairs, including 138 hard-quarter and 20 ramified tuples. Four independent full modular resultants for n<=2000 agree with the band formula. Runtime 2.64s, peak RSS 132928 KiB. These are scoped checks, not exhaustive coverage of all orders or square degrees. Examples (n,r,p,e): (49,9,19,1), (225,41,83,1), (841,9,19,2), (14161,9,19,3), (112225,17,43691,1); ramified (6385729,9,19,5), also in hard quarter. Degree 49 is already known in #92, but is a counterexample to restricted minus-two coverage in #186 and is captured by this distinct order family.

Exact obstruction: n=121, 2n+1=243=3^5. The stated order families contain only r=9, and p=19 is not admissible at degree 121 (2*19<121, 3*19<121, 2*19^2>121). Thus the candidate theorem alone cannot complete the proof. No assertion about other orders or primes at n=121; #186 has a different witness. See failure note.

## Handoff

Lean/lake/elan absent on PATH; Lean 4.36, cache, project tests and verifier NOT RUN. Fresh checkout replay not run. First formal goal: prove C_(2k+1)=1-4U_k+6U_k^2 and the Jacobi sign using reciprocity for k>=2; then cyclotomic product/order and second-band bridge (#92/#151). Next commands:
    python3 Yamamura/Research/check_negative_half_shift.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Next mathematical obligation: obtain a bound or independent mechanism forcing at least one of the negative primes into an admissible band, rather than just increasing the number of unrestricted candidates. In particular the candidate count does not establish this for prime-power or nearly prime 2n+1. No promotion to formal/linked, no complete proof.
