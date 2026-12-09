# Complete 7-adic squareclass classification

Refs #1 (target node, exploration), #13 (unresolved ramified sixth band),
#12/#20 (harmonic/Taylor technique). Primary role: mathematical research.
Candidate; finite-field full-period inverse cancellation is Lean verified, while the harmonic tree/Taylor classification is not. No route selection or target changes.

## Theorem

Let n>=9, n=1 mod 4, e=floor(log_7 n), q=7^e, m=floor(n/q),
a=v_7(n), d=n/7^a. Write h_j=sum_{k=1}^j 1/k, G_j=sum_{k=0}^{j-1} X^k,
H_m=sum_{k=1}^m X^k/k in F_7[X], A=q F_n and D=disc(F_n).
Put C_m(d)=Res(G_d,H_m) in F_7 and t=0 except when m=6 and a>0,
where t=e+v_7(h_d)-a. Then C_m(d) is nonzero, t>=0, and

    v_7(D) = a-e(n-1)+(7^a-1)t,
    7^(-v_7(D)) D mod 7 = d C_m(d).

In particular v_7(D) has parity a. If m=6,

    C_6(d) = d G_d(3)^2 G_d(5)^2,

so the normalized unit of D is a square. Thus every n=1 mod4 with
odd v_7(n) satisfies Yamamura (using the published alternating-group
containment); in the entire sixth band the discriminant is a square
in Q_7 exactly when a is even. In particular the ramified odd-square
sixth band left open in #13 contains **no** 7-adic witness, at any
precision. The other square-degree bands are the ones in #13.

For m<=5 an explicit finite criterion for the unit is d times
the norm of G_d in F_7[X]/(B_m), times m^(-(d-1)), where B_m is monic
and H_m=(1/m) X B_m. The norm depends only on d mod 2400. Thus
the displayed formula classifies every n in scope, including
nonsquare degrees. n=1 has D=1; n=5 is separately covered by
D=5384731/2592000, unit 6 mod 7 and valuation 0 (exact rational
discriminant check). The restriction n>=9 is needed for q>1.

## Proof candidate

By equation (2) of Cullinan--Gajek-Leonard, INTEGERS 25 (2025), A39,
D=n q^(-(n-1)) Res(G_n,A) for n=1 mod4. The rational coefficients of
A are 7-integral. Reduction modulo 7 gives A=H_m^q, since only indices
divisible by q survive, and q>1 kills the constant. Put B=G_n/G_(7^a),
a monic polynomial with B mod7=G_d^(7^a). Hence

    Res(B,A) mod7 = Res(G_d,H_m)^(7^a q) = C_m(d).

The following factorizations are in F_7[X]:

    H_1 = X
    H_2 = -3 X (X+2)
    H_3 = -2 X (X^2-2X+3)
    H_4 = 2 X (X-3)(X+1)^2
    H_5 = 3 X (X^4+3X^3-3X^2-X-2)
    H_6 = -X (X-1)(X-3)^2(X+2)^2.

The roots 3 and 5 have order 6; -1 has order 2.
In the quotient by the monic quadratic of H_3, X^24=-1; in
the quotient by the monic quartic of H_5, X^1200=-1.
These identities follow by modular multiplication of X, certified
in the companion script. Consequently all nonzero roots except
1 have even multiplicative order. Since d is odd and 7 does
not divide d, G_d is coprime to each H_m (at 1 its value is d).
Thus C_m(d) !=0. The product formula over the roots of G_d gives

    C_m(d) = m^(-(d-1)) product_{B_m(alpha)=0} G_d(alpha)

with multiplicities; the sign is +1 since d-1 is even, and the
product of the nontrivial d-th roots themselves is 1. For m<=5
all alpha have order dividing 2400 and alpha!=1, so G_d(alpha)
depends only on d mod2400, even at repeated roots. The norm
depends on root evaluations with multiplicity, not on periodicity
of the polynomial remainder in a nonreduced quotient.
For m=6 the root 1 contributes d and the other roots have even
multiplicity, giving the claimed C_6 expression.

For m<=5 the residues H_m(1) are 1,5,3,5,1, all nonzero.
Thus Res(G_(7^a),A) is a unit with residue
H_m(1)^(q(7^a-1))=1 (since 6 divides 7^a-1).
If a=0 this resultant is 1 for every m. Only m=6,a>0 remains.

### Harmonic tree: finite global bound, not a bounded-degree search

For k>=1, 0<=r<7, write

    h_(7k+r) = h_k/7 + U(7k+r),
    U(j) = sum_{i<=j, 7 not dividing i} 1/i.

U(j) is 7-integral. The full-period inverse cancellation input over odd-prime finite fields is kernel-checked in `Yamamura.Research.HarmonicFiniteField`; the block decomposition using it remains unformalized. If v_7(h_k)<=0, then every child has
valuation v_7(h_k)-1<0. Therefore to enumerate all positive
valuation indices it suffices to start at 1..6 and recursively
expand only the positive nodes. The following exact residues
give the complete tree, with valuations after the colon:

    depth 0: 6:2
    depth 1: 42:1, 48:1
    depth 2: 295:1, 299:1, 337:1, 341:1
    depth 3: 2096:1, 2390:1
    depth 4: 14675:1, 16731:1, 16735:1
    depth 5: 102728:1
    depth 6: empty.

This is the known finite J_7 phenomenon, independently checked
here by modular arithmetic. In particular every odd positive
node has valuation 1; none is an integer square. The residues
h_d/7 mod7 for the odd positive nodes in the listed order are
3,4,5,4,4,5,5. None equals -1.

For a compact formalization certificate, use
U(j) mod 7^r = U(j mod 7^r) mod 7^r for r>=1, because
one full period of units has inverse sum zero modulo 7^r
(pair each unit with its negative). If c=floor(log_7 j), then

    7^c h_j = sum_{b=0}^c 7^(c-b) U(floor(j/7^b)).

For every tree candidate j at depth c the code computes this
modulo 7^(c+3); all residues are nonzero, so every stated
valuation and positive-node unit is exact. A second algorithm
directly sums all j normalized rational terms and agrees at
every checked node. The finite empty level proves exhaustiveness
by induction, not a cutoff assumption. The largest tested index
is 719102; the proof concerns all indices.

For odd d coprime to 7, v_7(h_d)<=1. Also U(7k)=0 mod7
since all full blocks of seven have unit inverse sum zero mod7.
Iterating the recurrence therefore yields v_7(h_n)=v_7(h_d)-a
when a>=1 (the only borderline first step is v_7(h_d)=1,
where h_d/7 is a unit and U(7d)=0 mod7). If this valuation is
negative, v_7(1+h_n)=v_7(h_n). If it is zero, necessarily a=1
and d is one of the seven odd positive nodes. The residue
h_n=h_d/7 mod7 is one of 3,4,5; hence 1+h_n is a unit.
In all cases

    v_7(A(1))=e+v_7(h_d)-a=t <= e-a+1.

The nonnegativity of t follows from 7-integrality of A.

### Ramified sixth band

Let z be a primitive 7^j-th root, 1<=j<=a, and pi=z-1.
The Eisenstein polynomial Phi_(7^j)(1+T) gives
v_7(pi)=1/(6*7^(j-1)), with v_7(7)=1.
Integrating F_n'(1+T)=((1+T)^n-1)/T coefficientwise gives

    A(z)-A(1) = q sum_{k=1}^n binom(n,k) pi^k/k.

If b=v_7(k), binom(n,k)=n/k * binom(n-1,k-1)
bounds the valuation of the k-th summand from below by

    e+a-2b+k/(6*7^(j-1))
    >= e+a-2b+7^b/(6*7^(j-1)).

The consecutive difference in b of the last expression is
7^(b-j+1)-2, negative for b<j and positive for b>=j.
Its minimum is at b=j, and is at least
e-a+7/6 > e-a+1 >= t.
Hence A(z)/A(1) reduces to 1 in the residue field and
v_7(A(z))=t. Multiplying all 7^a-1 nontrivial 7-power roots
shows that the ramified resultant has valuation (7^a-1)t
and normalized unit 1 mod7: the unit of A(1) appears to a
multiple-of-six power, and every remaining ratio reduces to 1.

Multiply the ramified and unramified resultants and use the
discriminant identity. This gives the theorem. Since n-1 and
7^a-1 are even, the parity is a. A rational nonzero number is
a square in Q_7 iff its valuation is even and its normalized
unit is in {1,2,4} mod7, by Hensel. In m=6 the unit is
d^2 G_d(3)^2 G_d(5)^2, so the iff claim follows.

## Reproduction and verification limits

Run python3 Yamamura/Research/complete_septadic_squareclass.py
(Python 3.13.5, standard library only). Observed 6.09 s, peak
98056 KB; after the successful run only the explanatory comment
on repeated-root periodicity was clarified. All seven tree levels,
the independent direct-versus-layered harmonic calculation, two
quotient power identities and all tested odd residue classes
mod2400 for m<=5 passed. Direct independent multiplication
determinants: 36 full resultants (n=9,13,...,149), 13 ramified
resultants including n=108241=329^2 and all five relevant a=1
exceptional odd harmonic nodes, and 7 unramified determinant
checks. Example n=108241: v_7(D)=-541150 and unit 2 mod7.
Initial attempt wrongly included n=5 in q>1 reduction; direct
determinant found the mismatch, scope corrected to n>=9, n=5
computed separately with SymPy. The verification is not a
formal proof of the infinite theorem.

Lean/lake/elan absent; git ls-remote failed DNS in this environment.
Standard tests and verify.py NOT RUN. No formal declarations or
linked graph edges. First formal obligation: harmonic recurrence
and full-period unit inverse cancellation, followed by the finite
tree (use the layered certificate instead of a 719102-term sum).
Then the finite quotient power identities and Taylor bound.
Next commands:
    python3 Yamamura/Research/complete_septadic_squareclass.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The remaining obstruction is universal degree-dependent witnesses,
especially square n with all available fixed-prime tests locally
square. The sixth-band result rigorously rules out extending the
7-adic search in that band by higher precision; it is not a
counterexample to Yamamura. No complete target proof claimed.

Literature: Cullinan and Gajek-Leonard, INTEGERS 25 (2025), A39,
https://math.colgate.edu/~integers/z39/z39.pdf, eq. (2);
Eswarathasan and Levine, P-integral harmonic sums (1991),
https://doi.org/10.1016/0012-365X(90)90234-9 (harmonic tree
independently certified; no dependence on a quoted list).
