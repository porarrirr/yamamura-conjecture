# A complete dyadic and degree-prime mark cycle on actual composite roots

For #871, in the notation of #96 (dyadic marks), #260/#895 (q-free
filter), #256 (a single marked pair) and #851/#858 (gap two). This
is a paper obstruction with exact integer/finite-field checks, not
a Lean proof and not a counterexample to Yamamura or to a statement
restricted to the residual set.

## Precise result

There are infinitely many exponents e such that n=9·257^(2e)
is strictly in Q3 and, for the actual integer packets
W_d=Res(Phi_d,L_n F_n), d>1 dividing n, the following hold.

* The whole product W is locally square at 2, 3, 257, 19, 1543,
  13879 and 23131. At each of the last four primes exactly two
  packets have positive valuation and those valuations are odd.
* Strip the complete powers of just those four latter primes from
  every W_d. **Every single resulting packet** is an integral unit
  square locally at each of 2, 3 and 257. This applies to all
  6e+2 packets, not merely to four chosen orders.
* At 7 the whole product is a nonsquare unit. Thus some rational
  prime outside the four stripped sites has odd valuation in W.
  In particular these degrees do **not** satisfy OddSquare.Residual.

This refutes the auxiliary assertion that a nontrivial dyadic or
degree-prime character must remain on some packet after deleting
genuine locally square shared-odd pairs. Arbitrary regroupings of
the individually stripped packets cannot repair these particular
character rows. It does not compute every pairwise gcd or say all
other odd supports disappear. In particular the full q-filtered
gcd of #260 might contain additional primes. A proof using its
actual remaining support or other primes is not refuted.

## Example and full packet incidence

Take e=4795268737191936. In the table a prefix m with t trailing
digits means m p^(k-t) < n < (m+1) p^(k-t), with k=floor(log_p n).
The dyadic prefix is 6 at k=76778242244891382, t=2, and the
ternary prefix is 1 at k=48441677459218983, t=0. At 7 the prefix
is 2 at k=27348961701151077, t=0. The remaining prefixes, two
roots in F_p, orders, (depth,first unit) pairs, product of all
regular entries, and complete normalized unit are as follows:

| p | k | t | m | roots | orders | depth/unit | regular | full |
|---:|---:|---:|---:|---|---|---|---:|---:|
|19|18074282577070399|3|34745|7,17|3,9|(3,17),(1,3)|14|11|
|1543|7249028018125290|1|234535|681,728|3,771|(1,488),(1,723)|945|1068|
|13879|5579564332532839|1|203520|871,11949|9,2313|(1,11595),(1,11598)|1889|12315|
|23131|5295949668164607|1|48012828|9552,22106|771,2313|(1,10911),(1,21866)|3165|7981|

The normalization in each row is U=p^k F_n at the roots of
G_n=(X^n-1)/(X-1). Replacing this by L_n F_n multiplies the
d-packet by the unit (L_n/p^k)^phi(d), a local square. The
valuation and squareclass conclusions are unchanged. The full
product valuations at the four primes are 4,2,2,2. The displayed
full units are all nonzero squares. At 19 this uses the genuine
simultaneous gap-two and shared-odd phenomenon.

For clarity, the dyadic packet computation of #96 in this case
is short. With M the largest binary power at most n, shift M F_n
on X^a=1 by X^(-M); this does not change its determinant for
odd a. Modulo 8 it is I+2A+4B, where A has shifts -M/2 and
+M/2 with coefficients 1 and 1/3, and B has shifts -3M/4,
-M/4,+M/4 with odd coefficients. For a>1 dividing n the trace
of A vanishes, its second elementary coefficient is -a/3 (use
tr(A²) and a not dividing M), and tr(B) is odd exactly for
a=3. Hence the determinant is 5 except at a=3 where it is 1.
For a=1 direct substitution gives 5. Möbius inversion gives
W_d=5 mod8 precisely at d=3,9,771,2313, and 1 otherwise; the
odd scalar L_n/M contributes an even power. At 3 the monomial
leading term gives every packet residue 1 (the primitive roots
have product 1), including ramified conductors.

At q=257 the leading digit is 9 and the leading polynomial is
H_9(X)^(q^(2e)), where H_b(X)=sum_{j=1}^b X^j/j. The value
2520 H_9(1) is 190 mod q; the resultants of 2520 H_9 at
Phi_3 and Phi_9 are 148 and 45 mod q, both nonresidues. Thus
neither packets 3,9 nor the other packets have q-valuation.
Indeed Phi_(c q^j) reduces to Phi_c^phi(q^j) for c=1,3,9,
j>=1; the latter even exponent also shows those q-bearing
packets have positive q-character. Scalars have even exponents.

The primes 19,1543,13879,23131 are 3,7,7,3 respectively mod8;
all equal 1 mod3. Only 19 has negative q-character; the other
three equal 1 mod q. The entire removed integers at d=3,9,771,2313
are 19³·1543, 19·13879, 1543·23131, 13879·23131, respectively.
Each is 5 mod8 and 1 mod3, and only the first two have negative
q-character. All other W_d are untouched. This proves the
claimed simultaneous local squareness of every stripped packet.
The product of all removed integers is itself a square.

Finally n=3 mod6. The Band-2 criterion at 7 gives
3(2^n+1)=6 mod7, a nonzero nonsquare. Equivalently the monic
linear factor after removing X from H_2 has stationary product
(2^n+1)/3 up to squares. This uses the entire stationary
product. Since n is an odd square, the rational discriminant
is n L_n^(1-n) W and has exactly the same squareclass.

## Verification of the large-index arithmetic

Use the accompanying check with Python 3.12.16, python-flint
0.9.0 (FLINT 3.6.0). Primality is by trial division, orders by
direct exponentiation. Each log comparison follows from rational
bounds: write x as 2^a y, 1<=y<2, and use log y =
2 sum t^(2j+1)/(2j+1), t=(y-1)/(y+1). After 40 terms the
error is at most 2 t^81/(81(1-t²)); use the same bound for log 2.

At a table prime p the degree is prime to p, so all stationary
roots are simple modulo p and lift unramifiedly. Write b=floor(n/p^k).
The reduction is H_b(X)^(p^k). In F_p[X] write
b H_b=X(X-r)(X-s) h with r,s the two table roots, h monic.
For every monic factor f in the supplied computational splitting
of h the checker verifies f divides X^(p^deg(f)-1)-1; it also
checks the product is h. So reducing n modulo that period is
legitimate even without an irreducibility oracle. The checker
verifies X^n-1 is coprime to h, excluding **all** other contacts
including those in extension fields. With T=G_n/((X-r)(X-s)),
the regular product is
b^(3-n) T(0) T(r) T(s) Res(h,T).
Indeed deg T=n-3 is even, and Frobenius fixes the product.
Here T(0)=1/(rs), T(r)=n/(r(r-1)(r-s)), and similarly for s.
The checker computes T modulo each f by dividing X^n-1 by
(X-1)(X-r)(X-s), checks the identity and multiplies resultants.

At z=r or s let w be the Teichmüller lift, w^p=w. For a prefix
m with t trailing digits and k>t the actual value of p^k F_n(w)
modulo p^(t+1) is
sum_{j=0}^t p^j sum_{i<=floor(m/p^(t-j)), p∤i} w^i/i,
by partitioning the denominator valuations. For t=3 the checker
uses this formula directly; complete blocks of length
p^(4-j)(p-1) vanish in the corresponding inner sum by geometric
summation over translations by p^(4-j). For t=1 the lower sum
is evaluated in blocks of length p, whose ratio is z. The
constant term p^k vanishes at both precisions. This yields the
depths and first units without numbering astronomical degrees.

## Recurrence and scope

All integer exponent reductions in the proof use finitely many
fixed moduli M. Write M=257^a u with 257∤u. The largest a is at
most log_257(23131^2075), far below 2e. Thus the 257-primary
component stays zero for larger e and the other component is
preserved in one arithmetic progression by Euler's theorem.
On that progression the phases log_p(9·257^(2e)) mod 1 form a
translation on a finite torus. Simultaneous returns arbitrarily
close to the initial point occur infinitely often by compactness
(or Dirichlet approximation). All the windows above are strict.
This keeps every finite calculation, and the packet classification
already treats the additional higher powers uniformly.

The first unresolved obligation for #871 remains a surviving
odd full valuation at each prescribed residual composite root.
A low-prime or character-only statement neither proves nor
refutes that obligation.
