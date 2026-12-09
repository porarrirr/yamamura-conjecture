# Complete 5-adic square classes in degrees 1 mod 4

Refs #1; complements #2, #12 and #15. Primary role: mathematical research.
Candidate only; the first two `H_m` factor identities over `F_5` are formalized, while the full theorem is not; fixed target and route unchanged.

## Claim

For n>=5, n=1 mod 4, write n=5^a d with 5 not dividing d, q=5^e the largest power of 5 at most n, m=floor(n/q), D=disc(F_n).
Then

    v_5(D) = a-e(n-1)+(5^a-1)t,
    5^(-v_5(D)) D mod 5 = d                      if m=1,2,3,
                         = d^2 * (4 if 3|d else 1) if m=4.

Set t=0 when a=0 or m<4. Otherwise d begins with base-5 digit 4.
Set t=2 when its first two base-5 digits encode 20 or 24 (digits 40 or 44);
set t=1 when they encode 21,22,23. The two digits exist, since odd d
cannot equal 4. When t=2 there are at least three digits since d cannot
equal 20 or 24.

Consequently D is nonsquare in Q_5 iff a is odd, or m<4 and d=2 or 3 mod 5.
This settles all n=1 mod 4 with odd 5-valuation, conditional only on
the published alternating group containment for the Galois conclusion.
It also proves that NO odd square degree has a 5-adic witness, even
at singular resultants, strengthening the local obstruction to include
arbitrary 5-adic precision. The degree 1 case is trivial.

## Proof

Let G_k=1+X+...+X^(k-1), A=q F_n, H_m=sum_{i=1}^m X^i/i over F_5.
In Z_(5), A is integral and A mod 5 = H_m^q. Write
G_n=G_(5^a) B, where B mod 5 = G_d^(5^a).
This follows from (X^n-1)=(X^(5^a)-1)B and Frobenius. For a=0 use G_1=1.
The published discriminant formula is D=n q^(-(n-1)) Res(G_n,A)
(the sign is positive because n=1 mod 4).

The four factorizations over F_5 are:
H_1=X; H_2=3X(X+2); H_3=2X(X-2)(X+1);
H_4=-X(X-1)(X^2-X+1). The equivalent forms `H_1=X` and
`H_2=X(1+3X)` are kernel-checked in
`Yamamura.Research.FiveAdicHarmonicFactors`; the `H_3` and `H_4`
identities remain unformalized.
The nonzero roots have orders 4 (H_2), 4 and 2 (H_3),
and 1 and 6 (H_4). None is a root of G_d: d=1 mod 4 is odd
and 5 does not divide d, so G_d(1)=d !=0. Hence Res(B,A) is a
5-adic unit, with residue Res(G_d,H_m), by Frobenius.
The leading constants contribute their (d-1)-th power =1, and
Res(G_d,X)=1 since d is odd. For m=2,3, each root r of order
2 or 4 has G_d(r)=1 because d=1 mod 4. For m=4 the root 1
contributes d. For primitive sixth roots z,z^-1, the product
G_d(z)G_d(z^-1) is 1 if d=1 or 5 mod 6 (for residue 5,
G_d(z)=-z^-1), and 4 if d=3 mod 6 (z^d=-1 and
(z-1)(z^-1-1)=1). Thus the complementary residues are
1,1,1,d*(4 if 3|d else 1), respectively.

For completeness, independently check the ramified part of #12.
Let h_k=sum_{i=1}^k 1/i. In the base-5 tree,
h_(5k+r)=h_k/5+sum_{i<=5k+r,5∤i}1/i for 0<=r<5.
The latter sum is 5-integral. If v_5(h_k)<=0, every child has
valuation v_5(h_k)-1. Therefore only positive nodes need expanding,
starting at 1,2,3,4. The exact 19 rational checks are

    k: 1 2 3 4 20 21 22 23 24 100 101 102 103 104 120 121 122 123 124
    v: 0 0 0 2  1  0  0  0  1   0   0   0   0   0   0   0   0   0   0

No other positive node exists by induction on the number of digits.
Since d is odd, v_5(h_d)<=0. With E=e-a=floor(log_5 d),
the first nonpositive prefix is at digit 1 for m<=3, digit 2
for m=4 with second prefix 21..23, and digit 3 for the other
m=4 prefixes. Its valuation is zero in each case.
It follows that v_5(h_d)=-E+t.
If a>=1, iterating the recurrence gives v_5(h_n)=v_5(h_d)-a<0;
thus v_5(A(1))=e+v_5(1+h_n)=t<=E.

For a primitive 5^j-th root z (1<=j<=a), put pi=z-1,
v_5(pi)=1/(4*5^(j-1)). Integrating F_n'=G_n after translation gives
A(z)-A(1)=5^e sum_{k=1}^n binom(n,k) pi^k/k.
For b=v_5(k), binom(n,k)=(n/k)binom(n-1,k-1) implies the lower bound
e+a-2b+k/(4*5^(j-1)). The minimum over each b is attained at k=5^b;
consecutive differences in that lower envelope equal 5^(b-j+1)-2,
negative for b<j and positive for b>=j. The unique lower-bound
minimum is at k=5^j, so all terms have valuation >=
e+a-2j+5/4 >= E+5/4 > t. No equality calculation is needed here.
Therefore A(z)/A(1)=1 mod the maximal ideal and v_5(A(z))=t.
The norm of the ratio is 1 mod 5 (total ramification and every
conjugate reduces to 1). The norm of A(1) has valuation phi(5^j)*t
and normalized residue 1, since phi(5^j) is a multiple of 4.
Multiplying over j gives v_5(Res(G_(5^a),A))=(5^a-1)t
and normalized unit 1. For a=0 the empty product is 1.

Combining the two factors and the discriminant formula proves the
claimed valuation and unit. Parity is a, and the unit residues
give the stated square criterion by Hensel's lemma over Q_5.
For n an odd square, a is even and d is a square coprime to 5,
so all four bands yield a local square. This is not a global square.

## Verification, failure, and handoff

Python 3.13.5 / SymPy 1.14.0: 19 harmonic tree nodes, 25 exact rational
discriminants (5<=n<=101, n=1 mod 4), 14 independent resultant
congruences for ramified factors (a=1,2; d=1,9,13,17,21,101,121).
For the latter, independently accumulate A coefficients modulo
X^(5^a)-1 and 5^(w+1) where w is the predicted valuation; compute
an integer resultant with G_(5^a) and require residue 5^w.
This checks t=0,1,2, including singular cases beyond n=101.
An initial attempt using unreduced rational resultants timed out
after 200 seconds; modular reduction replaced that approach.
Formula enumeration (not independent exact checks): n=5,9,...,10001
gives 1380 local witnesses, including 32 singular m=4,a>0 cases;
all 49 odd square degrees are local squares. No claim of new
degrees relative to the combined finite search in #2.
Final replay took 15.19 seconds, peak RSS 136516 KB.

    python3 Yamamura/Research/five_adic_squareclass.py

Lean/lake/elan absent; standard harness NOT RUN. First unresolved
formal obligation: finite harmonic tree induction with rational
5-valuation; then the remaining H_3/H_4 identities, translation identity,
valuation bound and cyclotomic norm. Next commands on Lean 4.36.0 checkout:
lake exe cache get; python3 -m unittest discover -s tests;
python3 scripts/verify.py.

Remaining obstruction: odd square degrees cannot be handled by
5-adic witnesses at any precision. Need adaptive primes or a global
argument; no change to proof graph or active route.
