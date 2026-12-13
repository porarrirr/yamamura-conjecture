# Odd Frobenius degrees missed by short cyclotomic masks

Follow-up to [#899](https://github.com/porarrirr/yamamura-conjecture/pull/899)
for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870). We
keep its notation: (q) is an odd prime, (n=q^2), (W=R_qR_{q^2}) is
the actual harmonic conductor product, and a mask is (B=1+8sum u_i X^i).
The results below bound where odd parity can go undetected; they do not
establish odd parity. The bank of masks still has no useful height bound.

**Refined degree bound.** Let (kge2). A rational prime (p) of odd
valuation in (W) which is invisible to every mask of degree at most
(k) must satisfy
[
p<q,qquad f=operatorname{ord}_q(p)ge2k+3,qquad pge2k+7.
]
Consequently (k=min{jge2:(2j+7)^j>q}) suffices in the main
equivalence of #899. In fact the restrictions hold for every invisible
prime with odd (f) and any contact, independent of its exact depth.
The same degree bound therefore applies to the recovery in the cyclic
2-power subfield in #899.

## Harmonic restriction

The primes 2 and (q) are unit cases. If (p>q), degree one is already
locally sufficient by #899. For (p<q), write (p^ale n<p^{a+1}) and
(b=lfloor n/p^a
floor<p). Removing the initial monomial from the
leading reduction, a contact requires a root of (H_b(X)/X), with
(H_b(X)=sum_{j=1}^b X^j/j), of order (q) or (q^2). Its minimal
polynomial has degree at least (f). Odd rational valuation requires
odd (f), since both conductor residue degrees are multiples of (f).
Then (f>1). If (b-1=f), the root has degree (f), and the root
norm is ((-1)^f b=-b) from the constant and leading coefficients.
Its order divides both a power of (q) and (p-1), so the norm is 1.
Thus (b=p-1), but (H_{p-1}(1)=0) contradicts irreducibility of
(H_b/X). It follows that (fle b-2le p-3), and oddness gives
(fle p-4).

Two additional leading checks are useful in exact computation. For
(b=p-1), reciprocation preserves all contacts, as
(H_{p-1}(X)=-X^pH_{p-1}(X^{-1})). A primitive contact and its
inverse have distinct irreducible factors because their residue
degree is odd (for order (q^2), that degree is (f) or (qf)).
The additional root 1 gives (2f+1le p-2). For (b=f+2), the
contact has degree (f) (degree (qf) is too large). The one
remaining root of (H_b/X) must equal (b), since the contact's
root norm is 1 and the total root product is (b). Thus testing
(H_b(b)=0) is necessary.

## The boundary (f=2k+1)

Invisibility at degree (k) implies (p^k<q) and
(qequiv p^rmod (p^k-1)) for some (0le r<k), by the exact local
criterion of #899. Write (S_ell(X)=1+X+cdots+X^{ell-1}) and put
(C=S_f(p)/q); it is integral since (f>1) and (qmid p^f-1).
Because (f>k), grouping (S_f(p)) in (k) cyclic columns modulo
(p^k-1) gives at least one entry in each column, and at most
(fle p-4) entries. Multiplication by (p^{-r}) rotates the
columns. Thus the least nonnegative residue of (C) is at least
(S_k(p)). If (fle2k) this would give
(qle S_{2k}(p)/S_k(p)=p^k+1), impossible for the odd prime (q>p^k).

For (f=2k+1) the residue of (C) has all digits 2 except a single
digit 3. Thus it is (C_0=2S_k(p)+p^j) for some (0le j<k).
The inequality (C<S_{2k+1}(p)/p^k<p^k+S_k(p)+1/(p-1))
excludes (C_0+(p^k-1)), so (C=C_0). In particular
[
Cmid R_{k,j}:=operatorname{Res}ig(S_{2k+1}(X),2S_k(X)+X^jig),
]
by the integral resultant identity for the two evaluated polynomials.

For any nontrivial ((2k+1))-st root of unity (zeta),
(S_k(zeta)=-zeta^{-1}/(1+zeta^k)). The product of (1+zeta^k)
over those roots is 1 since (k) is coprime to (2k+1).
Thus (|R_{k,j}|) is the product of the absolute values of
(2-zeta^{j+1}-zeta^{j+k+1}). None is zero: two unit complex
numbers can sum to 2 only if both are 1, and the difference of
the two exponents is (k). Orthogonality of characters shows that
the sum of squares of the absolute values, across all (2k+1)
roots, is (6(2k+1)); the omitted identity root contributes zero.
AM–GM gives the bound (|R_{k,j}|le(6+3/k)^k).

For (kge4), (pge2k+5ge13), and
(Cge2p^{k-1}ge 2cdot13^{k-1}>7^k), a contradiction. For
(k=2) both absolute resultants are 55, and neither (2p+3)
nor (3p+2) can divide 55 for any prime (pge11).
For (k=3) the absolute resultants are 301, 49 and 301.
If (pge13) then (C>301); if (p=11) the respective values
are 267, 277 and 387, which do not divide those resultants.
This proves the stated restriction.

## Simultaneous blind degrees improve the asymptotic bound

If (kge9) and all degrees through (k) are blind at (p), then
[
qge p^{2k-2}+p^k-1.
]
To see this, the local criterion gives
(qequiv p^amod(p^k-1)), (qequiv p^bmod(p^{k-1}-1)),
with (0le a<k), (0le b<k-1). Since (S_k(p)(p-1)=p^k-1),
simultaneous congruences imply
[
q=p^a+S_k(p)ig(p^b-p^a+t(p^{k-1}-1)ig)
]
for an integer (t). Here (q>p^k), since a prime distinct from
(p) is never blind in a field of size exceeding (q). For (t<0)
the bracket is negative; for (t=0), positivity requires (b>a),
but then (pmid q), reducing (S_k(p)) mod (p).
For (tge2) the displayed value is at least
(S_k(p)(p^{k-1}-1)>p^{2k-2}+p^k-1) (expand the product).
Hence take (t=1), which forces (bge1) by reduction mod (p).
If (ale k-2), the displayed expression is minimized at
(a=k-2,b=1), giving exactly (p^{2k-2}+p^k-1).

If (a=k-1), the formula instead reads
(q=p^{k-1}+(p^k-1)S_b(p)). Modulo (p^{k-2}-1) this is congruent
to (p^b+p^{b+1}-1). For (ble k-4) the residue is already in the
canonical range and is not a power of (p) (its lowest digit is
(p-1)). Thus (b=k-d) with (din{2,3}). Modulo
(p^{b-1}-1), the same formula gives (p^d+p^{d+1}-1):
write (S_b=S_{b-1}+p^{b-1}) and note that (p^k-1) is divisible
by (p-1) so the (S_{b-1}) term disappears. Since (b-1>d+1)
for (kge9), the residue again is canonical and not a power
of (p). This contradicts blindness at degree (b-1) and
completes the bound on (q).

For an actual odd-degree contact combine the bound with (Cge S_k(p))
above. If (fle3k-2), then
[
qle rac{p^{3k-2}-1}{p^k-1}<p^{2k-2}+p^k-1,
]
where the last inequality follows by multiplying out. Thus (fge3k-1)
and (pge f+4ge3k+3). In particular
[
qge (3k+3)^{2k-2}+(3k+3)^k-1
]
is necessary for any odd prime to escape the degree-(k) masks.
This proves that the complete degree bound is asymptotically at
most ((	frac12+o(1))log q/loglog q), by taking the least (kge9)
for which the displayed lower bound exceeds (q) (or the better
small-degree bound above). This is an upper bound on the degrees
needed, not an assertion of sharpness or a bound on coefficient height.

## Exactly what a cubic blind prime could be

Suppose (f=3) and a prime (p) is blind to all linear masks.
Then (q=(p^2+p+1)/3) and (pequiv1mod12).
Indeed (q>p) and (qequiv1mod p-1) imply (qge2p-1).
The integer ((p^2+p+1)/q) is then less than (p-1), and
congruent to 3 modulo (p-1), so it is 3. Here (pge7) by the
harmonic bound. This forces (pequiv1mod3). Also
(pequiv qmod4); odd order gives ((p/q)=1), so the
required ((q/p)=1) implies (pequiv qequiv1mod4).
Conversely these conditions with (p,q) prime imply cubic
order and linear blindness. In this family (pge13), whence
(p^3le n<p^4) and (b=lfloor(p+2)/9
floor).
Since (q^2>p^3), the upper order is (3q>b-1):
the upper conductor cannot have any contact. The lower contact
exists exactly when
(gcd(H_b/X,X^q-1)) has a nonidentity root over
(overline{mathbb F}_p). Thus, should a contact of odd total
depth be found here, it would be a genuine witness missed by every
linear mask, not a case that can cancel against the upper layer.

## Where a direct linear sign can come from

This is a different use of a prime: it is a factor of the probe
denominator, not an odd divisor of (W). In an admissible linear
mask (B(X)=1-tX), (8mid t), every prime dividing its norm
(D=Phi_q(t)) is (q) or (requiv1mod q). Indeed (t)
has exact order (q) modulo every prime divisor other than (q).
At (q) the actual leading monomial gives ((W/q)=1).
At (n/2<r<n) the first-band monomial likewise gives +1.
For a residual root, primes (n/3<r<n/2) cannot give a negative
sign either, by the defining second-band test and admissibility.
Thus any negative admissible linear mask at a residual root needs
a prime factor (r>n) or a prime (r=jq+1) for even
(2le j<q/3) with ((W/r)=-1). This restriction alone
does not prescribe such an (r) or a negative norm mask.

For the latter subdegree primes (q<r<n) the leading digit is
(b=lfloor n/r
floor=lfloor q/j
floor) (as (jge2)).
Modulo (r), normalize by removing the common denominator scalar
raised to the even degree (n-1). The leading polynomial is
(H_b(X^r)), and Frobenius permutes (mu_nsetminus{1}).
Removing its monomial and interchanging the two resultant
polynomials of degrees (b-1,n-1) gives the character of
[
operatorname{Res}ig(H_b/X,S_n(X)ig)pmod r.
]
The upper residue degree is (q>b-1), hence no upper contact
is possible (the upper unit character can still contribute).

**A direct certificate above the earlier finite range.** At
(q=60{,}000{,}011), (n=3{,}600{,}001{,}320{,}000{,}121)
is in strict Q3. Take (r=900{,}002{,}445{,}000{,}419
=15{,}000{,}038q+1), a prime in Band 3. In the algebra with
monic relation (X^2+	frac32X+3=0) over (mathbb F_r), the
norms of (X^n-1) and (X-1) are
826512220552932 and 450001222500215, respectively. Their product
is 45804988039031 mod (r), of character (-1). The monic
normalization of (H_3/X) changes the resultant by a square, and
quotient and product of these two nonzero norms have the same
quadratic character. This gives nonsquareness of the actual
conductor product at this (q) without assuming an odd valuation
or constructing the large integers (R_q,R_{q^2}). No claim is
made that this (q) belongs to the residual set. The checker
replays the norm by both quadratic-pair multiplication and FLINT.

## A fixed small-height choice can fail at every dyadic power

For the actual Q3 roots (q=83,239,659), the prime (p=2q+1)
has (v_p(W)=1). Indeed (p<n<p^2), so the top digit is
(b=(q-1)/2). The lower leading contact is unique at the
nonidentity (q)-th root (z=147,105,168), respectively;
the upper residue degree (q) is greater than (b-1).
The roots lift in (mathbb Z/p^2mathbb Z) as (z^p).
The normalized evaluations (pF_n(z^p)) are (p) times
(55,259,41) modulo (p^2), respectively. No other contact
contributes; normalization of (A) differs from (pF_n) by a unit.
In each case (pequiv7mod8), so (2) has order (q) mod
(p). Consequently **every** linear mask with (t=2^u),
(uge3) and (q
mid u), is inadmissible: its denominator
(Phi_q(2^u)) is divisible by (p). This only obstructs that
family of probe heights (and does not treat (qmid u)); it is
not an obstruction to the general mask equivalence or a counterexample
to the conjecture. These finite roots are not residual roots.

## Exact verification and limitation

Run with Python 3.12.16, python-flint 0.9.0 and SymPy 1.14.0:
```sh
python3 Yamamura/Research/check_blind_cubic_harmonic.py --pmax 100000 --small-prime-max 43
```
The cubic scan checks 369 prime pairs (p,q), including 368
nontrivial modular gcds; no contact occurs. The largest root
is (q=3,330,767,161). Independently, to remove any upper
bound on (q), the small-prime scan factors (Phi_f(p)) for
every odd (3le fle p-4), for each odd prime (ple43).
It checks the prime factorizations and runs the leading and gcd
checks above: 108 integers, 28 eligible prime pairs before leading
checks, 7 lower gcds, no contact. There was no eligible upper lift.
These are strict finite statements about blind primes, not claims
that the corresponding (W)'s are nonsquare.

The resultant bound is a paper argument. Its elementary growth
comparison is checked in Lean 4.36; the small resultants and
arithmetic scans are exact Python/FLINT computations. The reverse
direction needed for the conjecture is still missing: the bounds
do not force an actual odd-valued prime in either layer.
