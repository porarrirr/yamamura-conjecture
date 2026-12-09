# Complete the ramified seventh-adic sixth band

Refs #1, #12, #13; mathematical research, exploration, node target.
Claim (candidate): for n>=9, n=1 mod 4, write n=7^a d, 7 not dividing d,
q=7^e<=n<7q, m=floor(n/q), A=q F_n and D=disc(F_n).
If m=6 then
`v_7(D)=a-e(n-1)+(7^a-1)t`, where t=v_7(q F_n(1)),
and the normalized unit of D is a nonzero square mod 7.
Hence D is a square in Q_7 iff a is even. In particular the omitted
ramified sixth band in #13 provides no witness for odd square degrees.
Moreover for every m=1,...,6 odd a gives a nonsquare D (n>=9).
The finite-field inverse-block cancellation input is Lean verified, but the harmonic tree and ramified norm remain unformalized. This is independent of assuming the finite harmonic tree conjecture.

## Finite harmonic tree

Put h_k=sum_{i=1}^k 1/i. The recurrence
h_{7k+r}=h_k/7+sum_{1<=i<=7k+r,7 not dividing i} 1/i
shows that v_7(h_k)<=0 implies each child has valuation v_7(h_k)-1.
Thus all positive nodes can be certified by testing the six roots and
the seven children of every claimed positive node. The exact list is
6 (valuation 2); 42,48,295,299,337,341,2096,2390,14675,16731,16735,102728
(all valuation 1). The accompanying script tests all 97 distinct nodes
using 7^6 h_k modulo 7^9 (all indices <7^7). The normalized sum is nonzero
modulo 7^9 at every tested node. Induction on base-7 length proves
there are no other positive nodes. In particular v_7(h_d)<=1 for odd d.

For r=0 the unit sum is zero mod 7 by complete residue blocks. The underlying cancellation of all finite-field inverse elements is kernel-checked in `Yamamura.Research.HarmonicFiniteField`; its blockwise instantiation is not.
Hence if v_7(h_k)<=1, h_k/7 has valuation <=0 and strictly dominates.
Repeated application gives v_7(h_n)=v_7(h_d)-a for odd d, and
if a>=2 or v_7(h_d)<=0 then v_7(h_n)<0, so t=e+v_7(h_d)-a.
For a=1 and v_7(h_d)=1, the only odd d are
295,299,337,341,14675,16731,16735. The modular certificate also gives
h_d/7 mod 7 respectively 3,4,5,4,4,5,5. None is -1, so
1+h_{7d} is a unit and t=e. Thus in all cases a>=1,
t<=e-a+1 (also t>=0 as A is 7-integral). No bound on t is needed
when a=0. The unit check matters because F_n(1)=1+h_n, not h_n.

## Ramified cluster

Use G_k=(X^k-1)/(X-1) and R=Res(G_n,A).
The discriminant identity for n=1 mod 4 is D=n R/q^(n-1)
(Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, eq. (2)).
Split G_n=G_{7^a} B, where B mod 7=G_d^(7^a).
A mod 7=H_m^q with H_m=sum_{i=1}^m X^i/i.
For m=6, H_6=-X(X-1)(X+2)^2(X-3)^2 in F_7[X].
The roots 5 and 3 have order 6, so neither is a root of G_d for odd d.
Also G_d(1)=d is nonzero. The complementary resultant is a unit
with residue Res(G_d,H_6)=d times a nonzero square
(the leading coefficient exponent d-1 is even and Res(G_d,X)=1).
The sign of swapping factors is +1 since deg G_d is even.

For a>=1 and 1<=j<=a, take a primitive 7^j-th root z and pi=z-1.
v_7(pi)=1/phi(7^j). Taylor expansion from F_n'=G_n yields
A(z)-A(1)=q sum_{k=1}^n binom(n,k) pi^k/k.
For b=v_7(k) each summand has valuation at least
e+a-2b+k/phi(7^j), bounded below by e+a-2b+7^b/phi(7^j).
The latter is minimized at b=j (successive differences 7^(b-j+1)-2);
the minimum is e+a-2j+7/6 >= e-a+7/6 > t.
Consequently A(z)/A(1) is 1 modulo the maximal ideal.
Its norm is 1 mod 7 since the extension is totally ramified,
and the normalized unit of A(1)^phi(7^j) is 1 mod 7.
Multiplying norms over j proves v_7(Res(G_{7^a},A))=(7^a-1)t
and normalized unit 1. For a=0 the same statement is the empty product.
Combining with the complementary factor yields the stated valuation
and the normalized unit d^2 times a square. Hensel's lemma yields
the claimed iff, since 7 is odd.

## Other leading digits

For m<=5, H_m(1) is nonzero (1,5,3,5,1 respectively).
All nonzero roots of H_m have even order: m=2 root 5 of order 6;
m=3 modulo X^2-2X+3, X^24=-1; m=4 roots 3 and -1;
m=5 modulo X^4+3X^3-3X^2-X-2, X^1200=-1.
These polynomial congruences can be checked by repeated squaring.
No such root can be a root of G_d for odd d. Therefore R is a unit,
and v_7(D)=a-e(n-1), with normalized unit d Res(G_d,H_m) mod 7.
This extends the nonsquare odd-a criterion to every band. The square
degree criteria of #13 for m<=5 are unchanged. No new witness for
square degrees in the sixth band is possible.

## Verification and handoff

Python modular harmonic tree: 97 nodes; all positive valuations matched.
Independent multiplication determinant of A modulo G_{7^a}:
n=301,329: a=1,t=1,v=6,unit=1; n=2205,108241=329^2:
a=2,t=1,v=48,unit=1. The latter is a genuinely ramified square degree.
The determinant uses minimum valuation pivots and precision 7^(V+1),
V=(7^a-1)t; each row subtraction is exact modulo that modulus,
with the nonunit pivot divided only to obtain its elimination multiplier.
These checks do not verify all degrees independently.
Lean 4.36/harness not run (lean/lake/elan unavailable locally).
First formal obligation: finite harmonic-tree recurrence and modular
certificate, then Taylor lower bound and ramified norm unit.
Replay `python3 Yamamura/Research/septadic_ramified.py`, then
`lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`.
Target and proof graph unchanged; no selected route or formal declaration.
No full proof: degree-dependent witnesses or a global square obstruction
are still necessary, especially for squares in the unresolved dyadic band.
