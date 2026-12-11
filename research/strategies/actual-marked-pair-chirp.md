# Actual three-mark content with square full local discriminant

Refs #1, #469 (chirp angular evaluation), #476, #659–#663.
Refutation research on a proposed *local inference*, not a
refutation of Yamamura's conjecture. All examples here use the
actual constant-one harmonic polynomial.

## The actual all-mark obstruction

Take q=121607, n=q²=14788262449, p=729643=6q+1. The degree belongs
to strict Q3. Here q=23 mod24 and p=19 mod24, p splits in
Q(sqrt(-q)), and (2/p)=(3/p)=(q/p)=−1. The normalization is
G=p F_n and the leading digit is b=20267. The complete
singular set on nonidentity n-torsion consists of exactly two
lower-conductor roots 596920 and 584262 in F_p. They are the
powers 58637 and 113902 of the primitive q-th root 64 and lie
in opposite imaginary quadratic labels. The lifted divided
digits are 265461 and 489549; both depths are exactly one.
The upper factor is a unit.

The normalized lower unit is 143083, upper unit 263348 and
full unit 398078, which is 322272² mod p. The full valuation
is two. Therefore p divides the **actual** quadratic content
exactly once and carries all three required characters in
#661, but is **not** a witness for nonsquareness. At this very
degree p=11 independently certifies nonsquareness: band 6,
full normalized residue 8 mod11, a nonsquare unit.
The example disproves a universal absence of all-mark
content and a blanket local angular rescue at an all-mark
opposite pair. It does not imply that the overall content
of this degree has all three required marks or that the
discriminant is globally square.

Related actual controls (the search targets only p<degree
and lower splitting without upper order lift):

| q | p | two lower first digits | lower unit | upper unit | full unit | sign |
|---:|---:|---:|---:|---:|---:|:---|
| 1811 | 3623 | 3121, 2897 | 2592 | 1878 | 2087 | − |
| 7307 | 102299 | 33108, 93088 | 59385 | 98393 | 56322 | + |
| 10691 | 21383 | 2005, 18742 | 665 | 3660 | 17621 | − |
| 121607 | 729643 | 265461, 489549 | 143083 | 263348 | 398078 | + |
| 321311 | 1927867 | 1527141, 1629614 | 930086 | 54170 | 1810309 | − |

Both large rows have the triple negative marks.
The 7307 row gives another actual square local example,
with an ordinary witness at p=11, band 2 and unit 2.
Both kinds of angular behavior therefore occur.

## Full normalization without forming degree-n coefficients

For p≤n and p not dividing n, write P=p^e≤n for the highest
power, H=P/p, and n'=floor(n/H)=bp+u, 0≤u<p. In G=P F_n
modulo p², only denominators divisible by H survive. On lower
q-torsion, compute the cyclic coefficient vector
```
P + sum_(j=1)^b X^(jP)/j
  + p [ (sum_(r=1)^(p-1) X^(rH)/r)(sum_(j=0)^(b-1) X^(jP))
        + sum_(r=1)^u X^(bP+rH)/r ].
```
Coefficients inside the square brackets are calculated modulo p,
then multiplied by p to lift; the other coefficients are mod p².
The identity holds by writing each lower-valuation denominator
as H(jp+r). Its normalized contribution is p/(jp+r)=p/r,
and its offset is jP+rH. Cyclic products can be computed
by ordinary polynomial multiplication then folding X^q=1.
This is O(p+q) coefficient preparation and a cyclic product,
not a loop through n coefficients. A separate verifier uses
geometric sums at each scalar lift, not cyclic coefficient folds.

For any cyclic q-th root z modulo p or p², h=(q+1)/2 and
ij≡h i²+h j²−h(i−j)² mod q. Thus one chirp convolution
evaluates the entire actual folded vector at z^j. We select
all active exponents before taking depths, avoiding sampling
bias. Another exact gcd computes the entire singular set by
reducing S_q modulo the actual monic leading K_b, with the
monomial removed. The p-power Frobenius twist does not affect
the set or the norm here (p≡1 modq).

For the upper product, P F_n mod p = (X K_b(X))^P.
The leading K_b has degree b−1<q in all rows. The upper
residue degree is q at these primes (p=1 modq but not modq²),
so the upper product is a unit. Computation uses
Phi_(q²)=S_q(X^q) in the degree-(b−1) quotient of K_b.
The Frobenius power and monomial product do not change the
norm. The actual upper residue is the resultant with the monic
K_b times the original leading coefficient to the power n−q.
An independent computation saturates K_b by its gcd with
X^q−1. On the saturated support Phi_(q²) evaluates to q;
on its complement the ratio (X^n−1)/(X^q−1) has invertible
denominator, so the second pair of resultants recovers the
same value, with multiplicities. All lower regular factors and
both first nonzero lifted digits also enter the final word.
At odd square n the extra rational discriminant factors
and denominator scaling are squares.

## Infinitely many repetitions of the **actual** obstruction

Fix (q,p) from the triple-mark square row (121607,729643),
and allow n=q^(2a). Let n0=q² and b,u=20267,587768 be the two leading p-digits
at n0, and keep those digits at n. For all growing a in this
selection, P=p^e eventually has e≥2. Since p≡1 modq, the
displayed folded lower vector then differs from the vector at
n0 only by omitting the constant p mod p²: X^P and X^H have
the same cyclic exponents, and b,u are the same. The singular
roots persist and their digits are now 265460 and 489548,
both nonzero. Thus p still occurs with actual content exponent
one and still supplies all three negative marks.

Every upper conductor q^j (j≥2) is a unit because
ord_(q^j)(p)=q^(j-1), whereas b<q. The upper angular squareclass
can be held fixed on an arithmetic progression of a. For a
root alpha of K_b of degree f≤b−1<q, its nonzero order divides
p^f−1, whose q-part is at most q by the lifting-of-orders
identity. Write D for the least common multiple of the parts
of these root orders prime to q. Choose a=1 modulo the order of
q² modulo D (use order one if D=1). Then
alpha^(q^(2a))=alpha^(q²) for all roots alpha. For alpha^q≠1
the product over upper levels telescopes:
```
     product_(j=2)^(2a) Phi_(q^j)(alpha)
           = (alpha^(q^(2a))−1)/(alpha^q−1).
```
At alpha^q=1 the product is q^(2a−1), giving the same
squareclass as q. The leading coefficient has even exponent
throughout. Thus the total upper unit has the original
squareclass; the shifted lower digits yield the word
709411 = 152506² mod p for the combined class. This exhibits
infinitely many genuine triple-mark collisions with square
full local class, once the digit-return condition is established.

We may additionally keep the leading band at 11 equal to 6
and keep the actual normalized word there nonsquare. The
degree of K_6 at 11 is 5 and q divides none of 11^f−1 for
1≤f≤5. Restrict a further so q^(2a) has the same residues
as q² modulo the orders of those roots and modulo 11. This
is another finite progression condition containing a=1.
The same S_n ratio argument at K_6 (and S_n(1)=n for the
root 1 if present) fixes the squareclass at 11 independently
of the denominators. Thus these degrees are all nonsquare
globally, even though the three-mark local pair is square.

To see that infinitely many a remain, intersect these
progressions, say a=1 mod L. The fractional parts of
2a log_2 q, 2a log_p q, 2a log_11 q specify the desired
dyadic interval and p/11 digits. At a=1 both the dyadic
and 11-adic rows are strictly interior. The second p-digit
lower endpoint is exactly the seed; approach it from above.
The closure of multiples of the rotation vector
2L(log_2 q,log_p q,log_11 q) is a compact subgroup of the
3-torus, and positive multiples are dense in that subgroup
and return indefinitely. The p-coordinate is irrational
because p and q are distinct primes. Hence arbitrarily small
return vectors with *positive* p-coordinate exist: take
arbitrarily small nonzero positive or negative returns by
pigeonhole, and use the inverse in the same closure if their
p-coordinate is negative, then approximate by arbitrarily
late forward points. The other coordinates stay interior.
This gives infinitely many growing a with the same b,u at p
and same leading band at 11 without any unproved independence
of logarithms.

The same proof works for the square row q=7307,p=102299
using shifted combined word 80134 and band 2 at 11, but that
row supplies the real-quadratic mark only, not all three.

## Replay

`python3 Yamamura/Research/check_actual_marked_pair_chirp.py`
(Python 3.12, FLINT 0.9, SymPy 1.14) verifies all five fixed
pairs, two independent nonsquare witnesses, scalar block
comparisons, and independent upper norm quotient checks.
Optional search:
`python3 Yamamura/Research/check_actual_marked_pair_chirp.py --qmax 500000 --kmax 54 --triple`.
The finite ranges were used for discovery only, not as a
universal exclusion. `python3 scripts/verify.py` checks the
Lean arithmetic (not the infinite recurrence, local-field
bridge or entire finite-field resultant). The next
obligation remains a pointwise nonsquare witness or actual
global contradiction for every strict-Q3 odd square.
