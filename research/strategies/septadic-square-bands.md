# Septadic bands for odd square degrees

Refs #1; builds on #2's Frobenius resultant reduction, complements the dyadic
candidates #4–#9. Primary role: mathematical research. Candidate; the geometric-polynomial Frobenius resultant compression is Lean verified, but the septadic band theorem is not.
Target and proof graph unchanged (exploration).

## Statement

Let n=s^2>=9 be an odd square, q=7^e the largest power of 7 <=n,
m=floor(n/q), and d=n/7^v_7(n), itself an odd square. Let D_n=disc(F_n).
The following conditions imply D_n is nonsquare in Q_7:

| m | condition |
|---|---|
| 2 or 4 | 3 divides d |
| 3 | d=25 or 33 mod 48 |
| 5 | d mod 2400 is in the set T below |

T = {25,129,169,289,409,481,489,625,729,769,825,841,1009,1081,1161,
1201,1209,1225,1249,1441,1521,1561,1609,1641,1681,1689,1801,1825,
1849,1969,2001,2025,2041,2049,2089,2121,2161,2361}.

For m=1 no witness exists at 7. For m=6 and 7 not dividing n the
discriminant is a 7-adic square; the ramified m=6 case is not covered.
For m<=5 the table is exhaustive for odd square n: all other residues
give local squares. The m=5 table is a finite computational lemma,
not yet formally verified. The m=2,3,4 conclusions have short algebraic proofs.

## Reduction and proof

Let G_j=1+X+...+X^(j-1), R=Res(G_n,qF_n) over Z_(7).
The published discriminant identity is D_n=n*q^(-(n-1))*R (n=1 mod 4).
Since n and q^(n-1) are rational squares, only R matters.
For H_m=sum_{i=1}^m X^i/i in F_7[X], reduction gives qF_n=H_m^q,
since exactly the coefficient indices k divisible by q survive.
Writing n=7^a*d, reduction of G_n equals
(X-1)^(7^a-1) G_d^(7^a).
Multiplicativity of resultants therefore gives
R mod 7 = H_m(1)^((7^a-1)q) Res(G_d,H_m)^(7^a*q).
The general finite-field Frobenius factorization and resultant compression
underlying this reduction are kernel-checked in
`Yamamura.Research.SeptadicFrobeniusResultant`; lifting the statement to the
exact septadic hypotheses and evaluating the linear-factor bands remains unformalized.
For m<=5, H_m(1)=(1,5,3,5,1) respectively, all nonzero;
the first factor is 1, and Frobenius fixes the second. For m=6 it is
zero if a>0; otherwise R mod 7=Res(G_d,H_m).
A nonzero nonsquare residue proves D_n nonsquare in Q_7.
A nonzero square residue proves it is square in Q_7 by Hensel's lemma.

Factor H_m=c X B_m, where c=1/m and B_m is monic.
Because d is odd, Res(G_d,H_m)=c^(d-1)*prod_{B_m(alpha)=0} G_d(alpha),
counting multiplicities. The factor c^(d-1) is a square.
The factorizations over F_7 are:
B_1=1; B_2=X+2; B_3=X^2-2X+3;
B_4=(X-3)(X+1)^2;
B_5=X^4+3X^3-3X^2-X-2;
B_6=(X-1)(X+2)^2(X-3)^2.
For m=2 and 4, the relevant roots 5 and 3 have order 6,
and G_d(-1)=1. An odd square d is 1 or 3 mod 6.
When d=1 mod 6, G_d(5)=G_d(3)=1. When d=3 mod 6,
G_d(5)=3 and G_d(3)=-1, both nonsquares. This proves both bands.
For m=6, the simple root 1 contributes d (a square mod 7),
the other factors are nonzero squares since d is odd.
For m=3 the roots lie in F_49 and have sum 2 and product 3.
If S_0=2, S_1=2 and S_{j+2}=2S_{j+1}-3S_j mod 7, the
product of G_d at the two roots is (3^d-S_d+1)/2 mod 7.
Neither root is 1 or 0; period 48 follows from F_49^*.
Evaluating d=1,9,25,33 (all odd square classes mod 48)
gives the full resultant residues 1,2,3,5 respectively.
For m=5, in F_7[X]/(B_5), X^2400=1 and G_2400=0,
checked by repeated multiplication by X (explicit finite certificate).
Consequently G_d mod B_5 is periodic modulo 2400, as is c^(d-1).
The norm is the determinant of multiplication by G_d in the quotient,
in the basis 1,X,X^2,X^3. Enumerating the 88 odd square classes modulo
2400 gives no zero residues and exactly the 38 members of T as nonsquares.
The accompanying script checks the period and computes these residues.
No irreducibility assumption for B_5 is needed.

## Consequences beyond a finite range

1. For n=9^k, k>=1, d=n. The 7-adic nonsquare test succeeds
precisely in the following bands: m=2,4 always; m=3 iff k is even;
m=5 iff k mod 20 lies in {3,9,10,11,18,19} (20 represents 0).
The cycle follows from 9^21=9 mod 2400 and 9^k mod 48 alternating
9,33. All other bands give a local square. In particular this yields
infinitely many prime-power-square cases (not covered by the odd-power
theorem in the paper).
The exact natural density among exponents k of these 7-adic witnesses is
[log(3/2)+log(5/4)+(1/2)log(4/3)+(3/10)log(6/5)]/log(7)
= approximately 0.425069. Indeed, on every residue class of k mod 20,
the fractional parts of k log_7(9) are equidistributed (irrational
rotation; rationality would contradict unique prime factorization).
The band m occurs for fractional parts in [log_7(m),log_7(m+1)).
This density is not a joint dyadic/septadic density or a proof of the
remaining exponents.

2. Infinitely many odd square degrees in the third dyadic quarter
[3Q/2,7Q/4), Q=2^floor(log_2 n), have a 7-adic nonsquare witness.
Indeed irrationality of log_2(7) implies infinitely many e with
3/2 < 2*7^e/Q < 13/8 for Q=2^floor(log_2(2*7^e)).
Choose n=s^2 in (13Q/8,7Q/4) with s an odd multiple of 3.
Such s exist for all sufficiently large Q, since the interval of
square roots has length tending to infinity and the progression has
spacing 6. Then 2*7^e < n < 3*7^e, so m=2, and 3|d.
Thus 7 excludes infinitely many degrees not excluded by the dyadic
candidate. No simultaneous independence of three logarithms is used.
Concrete example n=25: v_7(D_n)=-24, normalized unit=5 mod 7,
independently checked by SymPy exact rational discriminant.

The group conclusion uses the published alternating-group containment,
not yet formalized here. None of the above implies universal coverage;
fixed-prime obstructions in #5/#7 remain relevant.

## Replay and verification

Python 3.13.5: python3 Yamamura/Research/septadic_square_bands.py
34 direct multiplication determinants in F_7[X]/(G_n), for odd
7<=n<=65 plus 81,121,169,225, matched the reduced resultant residues.
This includes nonsquare and ramified controls. Finite period checks
and all odd-square residue classes in m=2,3,5 were exercised.
The m=4 and unramified m=6 character claims also have finite controls.
The finite-field Frobenius-resultant reduction is now formalized generally.
First remaining formal goal: instantiate it at the septadic reduction data
and formalize the two linear-factor bands.
The m=5 certificate should be checked via ordinary kernel-checked
finite-field arithmetic, not native_decide or axioms.
Next commands: python3 Yamamura/Research/septadic_square_bands.py;
lake exe cache get; python3 -m unittest discover -s tests;
python3 scripts/verify.py.

Literature: Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39,
https://math.colgate.edu/~integers/z39/z39.pdf, eq. (2).
