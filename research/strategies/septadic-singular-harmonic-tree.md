# Complete 7-adic square classes in odd degrees

Refs #1, #12, #13, #15; target node (exploration). Primary role:
mathematical research. Candidate only; the odd-order obstruction and two
finite quotient power certificates are Lean verified, while the harmonic-tree
and norm arguments are not. The fixed target and active route remain unchanged.

## Claim

Let n>=9, n=1 mod 4, a=v_7(n), d=n/7^a, e=floor(log_7 n),
q=7^e, m=floor(n/q), H_m=sum_(k=1)^m X^k/k over F_7,
G_d=1+X+...+X^(d-1). Set A=qF_n and t=v_7(A(1)).
Write R=Res(G_n,A), D=disc(F_n).

Then for every such n:
* r=Res(G_d,H_m) is nonzero in F_7.
* v_7(R)=(7^a-1)t, where t=0 for m<=5.
* R/7^v_7(R) reduces to r.
* v_7(D)=a-e(n-1)+(7^a-1)t, and D's normalized unit reduces to d*r.
Thus D is a square in Q_7 iff a is even and d*r is a quadratic residue.
In particular **every n=1 mod 4 with odd v_7(n) has a nonsquare
discriminant**, with no restriction on the cofactor. For m=6 the unit
is always a square, and this criterion becomes exactly the parity of a.
Consequently the previously unresolved ramified sixth band in #13
never gives a witness for an odd square n. Together with #13 this
completes the local classification for all odd square degrees.
n=1 is trivial; n=5 is separate (e=0, constant term survives), with
D=5384731/2592000, unit 6 mod 7. No universal square-degree result claimed.

## Root exclusion

A reduces to H_m^q since e>=1 and only indices divisible by q survive.
The monic polynomials B_m= m H_m/X factor in F_7 as follows:
B_1=1; B_2=X+2; B_3=X^2-2X+3; B_4=(X-3)(X+1)^2;
B_5=X^4+3X^3-3X^2-X-2;
B_6=(X-1)(X+2)^2(X-3)^2.
All roots other than 1 have even multiplicative order: 3^3=5^3=-1,
and in the quotients by B_3 and B_5 respectively X^24=-1 and X^1200=-1.
The latter identities are finite exact certificates using successive
multiplication by X in the monomial basis; no irreducibility premise
is needed. If z^k=-1 and z^d=1 for odd d, raising the first identity
to d gives -1=1, a contradiction. The root 1 cannot be a root of
G_d because G_d(1)=d is nonzero in F_7; likewise X=0 is excluded.
Hence gcd(G_d,H_m)=1 for every odd d coprime to 7, including m=5,6.

## Finite harmonic tree

Let h_N=sum_(k=1)^N 1/k in Q. For N=7j+r, 0<=r<7,
h_N=h_j/7+U_N, where U_N=sum_(k<=N,7 does not divide k)1/k is
7-integral. For r=0, U_N=0 mod 7 by complete blocks of nonzero residues.
If v_7(h_j)<=0 then every child has valuation v_7(h_j)-1<0.
Therefore every positive-valuation node has only positive-valuation
ancestors (until the first base-7 digit). Evaluate h_1,...,h_6 and
expand ALL seven children of every positive node, computing rational
residues exactly by the recurrence. The accompanying finite certificate
starts at modulus 7^10, loses one digit at each tree level, and checks
each positive node has a nonzero representative before obtaining its
exact valuation. Positive nodes by depth are:
1: 6 (valuation 2);
2: 42,48;
3: 295,299,337,341;
4: 2096,2390;
5: 14675,16731,16735;
6: 102728;
7: none.
All listed nodes except 6 have valuation 1. Every positive node is
nonsquare, though we only need that every odd node has valuation <=1.
There is no unbounded search assumption: once a level is empty,
the negative-child implication excludes positive nodes at every depth.

Since d is odd, v_7(h_d)<=1. Applying the r=0 recurrence repeatedly
gives v_7(h_n)=v_7(h_d)-a: at the first step h_d/7 has valuation <=0
and U has valuation >=1, so cancellation is impossible, and the
same argument applies inductively. For an odd square d the stronger
bound v_7(h_d)<=0 holds. This includes a=0 as a tautology.

When m<=5, H_m(1) is respectively 1,5,3,5,1, so A(1) is a unit.
When m=6, H_6(1)=0, hence t>0 and
t=e+v_7(h_d)-a <= e-a+1. In particular for square d, t<=e-a.

## Ramified norm calculation (independently stated)

Factor G_n=G_(7^a)*B over Z_(7), with B monic and reduction
G_d^(7^a). Its resultant with A is a unit by root exclusion and
reduces to r^(7^a q)=r. For a=0 this is the whole calculation.

For each 1<=j<=a, take z a primitive 7^j-th root, pi=z-1, and
E=6*7^(j-1). The polynomial Phi_(7^j)(1+T) is Eisenstein of degree E
(constant 7; reduction T^E), so v_7(pi)=1/E. Integration of
F_n'(1+T)=((1+T)^n-1)/T gives exactly
A(z)-A(1)=q sum_(k=1)^n binom(n,k) pi^k/k.
If b=v_7(k), each summand has valuation >=e+a-2b+k/E,
using binom(n,k)=n/k*binom(n-1,k-1). For fixed b the lower bound is
minimized at k=7^b; the sequence 7^b/E-2b has adjacent differences
7^(b-j+1)-2, negative for b<j and positive for b>=j.
The unique minimum is k=7^j (j<=a); equality in the binomial bound
holds there because every (n-i)/i for 1<=i<7^j is a 7-adic unit.
Thus v_7(A(z)-A(1))=e+a-2j+7/6 >= e-a+7/6.
This is strictly greater than t, since t=0 for m<=5, and
t<=e-a+1 for m=6. Therefore A(z)/A(1) is 1 modulo the maximal
ideal of Q_7(z). Its norm is a 7-adic unit reducing to 1. The norm
of A(1) is A(1)^E; its valuation is E*t and its normalized
unit reduces to 1 by Fermat's theorem (6 divides E).
Summing E over j=1,...,a gives 7^a-1. Multiplication by the
unramified resultant proves both formulas for R.

The discriminant identity D=n*q^(-(n-1))*R follows from the
published resultant formula (sign positive for n=1 mod 4).
Since n-1 and 7^a-1 are even, valuation parity is exactly a,
and the normalized unit is d*r. In band m=6 the displayed
factorization gives r=6^(d-1)*d*G_d(3)^2*G_d(5)^2
(the monomial X contributes 1 since d is odd). Thus d*r is a
nonzero square. This settles the singular band, without assuming
a small cofactor or applying the nonzero-mod-7 resultant test to
a vanishing resultant.

## Independent verification and handoff

Run:
    python3 Yamamura/Research/septadic_singular.py

Python 3.13.5 / SymPy 1.14.0: finite harmonic tree terminated,
both quotient power identities verified, and 24 exact rational
discriminants (n=9,13,...,101) matched unit and parity. Direct
coefficient reduction modulo Phi_(7^j) independently verified
ramified blocks for n=301,329,2205,108045,108241 (including a=4 and
odd square n=329^2). No Taylor identity used in those direct checks.
Observed runtime 18.70s, peak RSS 136080 KB.
The proof is finite plus general arguments, not extrapolation.
No external novelty claim. Related: Cullinan–Gajek-Leonard,
INTEGERS 25 (2025), A39, eq. (2),
https://math.colgate.edu/~integers/z39/z39.pdf.

The root-order obstruction and quotient recurrence certificates are
kernel-compiled in `Yamamura.Research.SeptadicOddOrder` and marked formal.
First remaining goal is the interpretation of the list recurrence as
multiplication by X modulo a monic polynomial in F_7[X], followed by the
harmonic recurrence and norm theorem. Next commands:
    lake exe cache get
    lake env lean Yamamura/Research/SeptadicOddOrder.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
The original conjecture remains open: in particular this rules
OUT a 7-adic witness for square degrees in the entire sixth band,
so a degree-dependent different prime or global argument is required.
