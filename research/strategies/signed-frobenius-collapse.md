# Signed Frobenius collapse and actual inverse-Frobenius witnesses

[Parent #1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
Extends the fixed-period probes of #588, the nonperiod edges of
#590/#592, and the conductor-neutral sign probe of #599. The angular
criterion below is different from the inverse-support **zero** bound
of #600. No endpoint, graph, target, or verifier change.

## 1. Actual unit transfer and coprime conductor blocks

Let \(n=s^2\) be odd, \(p\) an odd prime, and \(q=p^e\) with
\(b=\lfloor n/q\rfloor<p\). Write
\(H_b=\sum_{i=1}^b X^i/i,\ K_b=bH_b/X,\ S_v=\sum_{i=0}^{v-1}X^i\).
Reducing \(qF_n\) gives \(H_b(X^q)\). The \(q\)-power Frobenius
permutes the roots of \(S_n\) with multiplicities. Consequently the
normalized full resultant reduces to
\(b^{1-n}\prod_{\alpha:K_b(\alpha)=0}S_n(\alpha)\), retaining all
multiplicities; \(b^{1-n}\) is square. The discriminant prefactor
\(n/q^{n-1}\) is square as well. A negative character of the stated
nonzero product therefore certifies the actual discriminant.

For the individual norm with \(d>1,d\mid n\), \(p\nmid d\),
\(\operatorname{Res}(\Phi_d,qF_n)\) reduces to
\(b^{-\varphi(d)}\prod_\alpha\Phi_d(\alpha)\).
Swapping resultants brings no minus (the cyclotomic degree is even)
and primitive \(d\)-th roots have product one. Now suppose \(n=CU\)
with \(\gcd(C,U)=1\). The identity
\[
 \prod_{m\mid U}\Phi_{dm}(X)=\Phi_d(X^U)\quad(d\mid C)
\]
follows by taking orders of the preimages of primitive \(d\)-th
roots. For \(d=1\) omit the factor \(\Phi_1\) on the left;
its packet instead evaluates to \(S_U\). Thus complete coprime
conductor packets can be compared after exponentiation on the
harmonic roots, even when no single prime of \(U\) acts trivially.
In this packet interpretation assume \(p\nmid n\) and the products
compared are nonzero; this does not determine angular units
after a zero reduction.

Let \(T\) be the lcm of the orders of the nonzero harmonic roots
in the residue splitting field. If \(U\equiv\epsilon p^j\bmod T\)
with \(\epsilon=\pm1\), evaluation at the \(U\)-th powers is
Frobenius on the root multiset, or Frobenius followed by inversion.
For \(d>1\), \(\Phi_d\) is reciprocal with even degree, so the
extra product of powers in the inverse case is square in
\(\mathbb F_p^\times\). The complete \(d\)-packet has the same
unit sign as the original \(d\) factor. For \(d=1\), if no
harmonic root is 1, its sign is \(+1\) in the direct case and
\(\chi_p(b)\) in the inverse case:
\(\prod_\alpha(-\alpha)=K_b(0)=b\).
If 1 occurs with multiplicity \(r\) and \(p\nmid n\), the
inverse correction when comparing odd square exponents becomes
\(\chi_p((-1)^r b)\), since the factors at 1 are squares.

There is an exact scalar exit not requiring factorization of \(n\).
If no harmonic root is 1 and \(n\equiv-vp^j\bmod T\), for
any positive \(v\), then
\[
 \prod_\alpha S_n(\alpha)=
    (-1)^{(b-1)(v+1)} b^{-v}\prod_\alpha S_v(\alpha).            \tag{1}
\]
Multiply \(\alpha^n-1\) by \(-(\alpha^{p^j})^v\), obtaining
\((\alpha^{p^j})^v-1\), and multiply over the Frobenius permutation.
This does not require \(v\) to be a valid degree in the band.
At \(v=1\) the sign is exactly \(\chi_p(b)\).
An orbit-wise version allows different direct/inverse choices
and Frobenius powers on different irreducible factors.
An inverse orbit of monic polynomial \(Q\) contributes a correction
\(\chi_p(Q(0))\) for odd \(v\). The permutation preserves each such
orbit, so the products and extra squares are in the prime field.
For \(v=1\), if \(p\equiv1\bmod4\), no inverse orbit has a
negative correction: such a correction would make its root
nonsquare in the orbit field, so its order is divisible by 4,
whereas \(-p^j\equiv-1\bmod4\) is not a square. A negative
even-degree inverse orbit at \(p\equiv3\bmod4\) again has a
nonsquare root; its order is divisible by 8, forcing
\(p\equiv7\bmod8\) and odd \(j\).
These observations do not restrict a negative base norm at \(v>1\).

## 2. Exact inert Band-3 criterion

Here \(K_3=X^2+\frac32X+3\) has split field discriminant \(-39\).
Take an inert prime \(p>3\), with both roots \(\alpha,\beta=\alpha^p\)
distinct from 1, and write
\[
 A=\operatorname{ord}_p(3),\qquad
 B=\operatorname{ord}(\alpha/\beta),\qquad T=\operatorname{ord}(\alpha).
\]
Then \(A\mid p-1,\ B\mid p+1\), and
\(A=T/\gcd(T,p+1),\ B=T/\gcd(T,p-1)\).
With odd Frobenius exponent in (1), the necessary signed shifts
are \(A\mid s^2+v,\ B\mid s^2-v\). For the odd part of \(T\)
these are sufficient; its two-part is checked independently.
Unlike ordinary shifted periods, the norm and torus components
are attached to **opposite** shifts of \(s^2\).

For \(v=1\), negativity requires \((3/p)=-1\). Then \(\alpha\)
is nonsquare in \(\mathbb F_{p^2}\) since its norm is 3, so \(T\)
has the full two-part of \(p^2-1\) and \(8\mid T\).
The congruence \(s^2\equiv-p\bmod T\) requires \(p\equiv7\bmod8\);
combining with \((3/p)=-1\) gives \(p\equiv7\bmod24\).
Conversely, in that sector write \(w=v_2(p+1)\),
\(A=2A_0,\ B=2^wB_0\), \(A_0,B_0\) odd. The odd parts are
coprime and \(T=AB\). The required congruence is exactly
\[
 \boxed{A_0\mid s^2+1,\qquad B_0\mid s^2-1,\qquad
                 v_2(s^2-1)=w.}                              \tag{2}
\]
Indeed \(v_2(T)=w+1\), \(p\equiv-1+2^w\bmod2^{w+1}\).
This also explains why the ordinary inverse at shift \(-1\)
cannot work at these primes and odd-square degrees (\(8\mid T\)).
The two parts can be short-listed from the indicated integers,
with \(p\equiv1\bmod A_0\), \(p\equiv-1\bmod B_0\),
\(p\equiv-s^2\bmod2^{w+1}\); the actual orders and band still
have to be checked. In the sector \(p<T\), each divisor
pair yields at most **one** prime at any depth:
take the least residue \(-s^2\bmod T\). This gives a pointwise
list of at most \(\tau((s^2+1)/2)\tau(s^2-1)=s^{o(1)}\)
candidates before the band, primality, and order checks. It
does not enumerate the \(p\ge T\) sector. The checker
independently recovers all the \(v=1\) anchors from this list,
not from a prime scan.

The small norms in (1) are
\(N(S_1)=1,\ N(S_2)=5/2,\ N(S_3)=13/4,\ N(S_5)=781/16,\
N(S_7)=25453/64\),
by substituting \(\alpha^2=-3\alpha/2-3\).
Every row below gives a negative character of
\(\prod S_{s^2}(\alpha)\) directly. In none of these rows does
\(s^2+v\) vanish modulo \(T\).

| \(v\) | prime \(p\) | depth \(e\) | root \(s\) | \(T\) | unit residue |
|---:|---:|---:|---:|---:|---:|
|1|151|4|40243|7600|101|
|1|151|4|40357|7600|101|
|1|1399|4|3676651|652400|933|
|1|7951|3|1349993|3010400|5301|
|2|25367|6|30470573145037|13405931|23958|
|3|229|5|1374855|2622|227|
|3|653|5|20551901|142136|115|
|5|109|4|21215|2970|54|
|7|107|4|20641|2862|97|

The roots \(40357\) at \(p=151\) and \(30470573145037\) at
\(p=25367\) are prime. The even \(v=2\) case needs odd \(T\),
as \(s^2+2p\) is odd; the negative sign here is the character
of \(5/2\), not the character of 3. For any fixed eligible
prime, fix a root class \(s_0\bmod T\).
The irrational rotation by \(\log_2p\) has bounded-gap returns
for which \([3p^e,(3+\eta)p^e)\) lies strictly in Q3 for fixed
sufficiently small \(\eta>0\): align \(3p^e\) to an open phase
inside the Q3 mantissa interval with room for that endpoint.
The square-root interval grows and has fixed positive relative
width. Choose \(s\equiv s_0\bmod T\), odd and \(p\nmid s\) by CRT.
When \(\gcd(v,T)=1\), this is a prime-admissible class and PNT
in this fixed AP gives infinitely many **prime** \(s\);
adding an independent prime divisor by CRT instead gives
infinitely many composite \(s\). These are actual infinite
witness families, not a claim about primes at polynomial values.

## 3. Exact shallow-depth limits for the inverse-Frobenius branch

The \(v=1\) branch cannot hit when \(M=(s^2+1)/2\) is prime.
In (2), \(A_0\ne1\), since \(A=2\) requires \(p\mid3^2-1=8\).
Hence \(A_0=M\) forces \(p\ge2M+1=s^2+2\), incompatible with
Band 3. The Q3 degree \(29^2\) with \(M=421\) illustrates this
no-candidate result, not square discriminant.

A similar obstruction for \(v=3\) is that \(M'=(s^2+3)/4\)
is prime, for \(s\ge5\). Indeed \(A\mid4M'\), and if
its odd part is 1 then \(A\mid4\) forces \(p\mid3^4-1=80\).
The only possible odd prime is 5, which is split here.
Otherwise \(M'\mid A\) and \(p\equiv1\bmod M'\) odd forces
\(p\ge2M'+1>s^2/3\), so no Band-3 depth can occur.
At \(s=5\) both prime obstructions hold (13 and 7), though
actual \(n=25\) is detected by the different edge rule of #590.

At **depth one** let \(p\in[X,2X]\), \(v=1\).
Then \(AB=T\le s^2+p\le10X\).
Every prime divisor of \(A_0=A/2\) is \(1\bmod4\), by (2).
The [classical Landau bound](https://arxiv.org/pdf/2105.05048)
for sums of two squares bounds the number of such integers up
to \(Y\) by \(O(Y/\sqrt{\log Y})\).
For \(A\le Y\), charge primes to \(3^A-1\); summing log sizes
over permissible \(A\) costs \(O(Y^2/\sqrt{\log Y})\).
For \(A>Y\), \(B\le10X/Y\), and charge to
\(N((4\gamma)^B-4^B)\) with \(\gamma=\alpha/\beta\).
In characteristic zero \(4\gamma\) is integral and both conjugates
of \(\gamma\) have modulus 1; their trace is \(-5/4\),
so \(\gamma\) is not a root of unity. This norm is nonzero and
has magnitude at most \(4\cdot16^B\).
Summing over all these \(B\) and dividing log costs by \(\log X\)
counts distinct primes. Choose \(Y=X^{1/2}(\log X)^{1/8}\) to obtain
\(O(X/(\log X)^{5/4})\) eligible primes, not a count of degrees.
Only the norm half obeys the sum-of-two-squares restriction;
imposing the same condition on \(B\) would overstate the saving.

At **depth two**, despite a shift of size \(p\), a uniform
high-period exclusion holds. Let \(I=(p^2-1)/T\le L\) and write
\(c=(s^2+p)/(p^2-1)=a/b\) in lowest terms. Then \(3<c<5\)
and \(b\le L\), since \(T\mid s^2+p\).
Affine completion gives
\[
 (2ap-b)^2-ab(2s)^2=b^2+4a^2 .
\]
For fixed \(a/b\) and \(p\in[X,2X]\), the rational slope
\((2ap-b)/(2s)\) lies within \(O(b/X^2)\) of \(\sqrt{ab}\)
and has denominator at most \(8X\). Two distinct points cannot
give the same slope: the positive constant defect would force
the same \(2s\), hence the same \(p\). Rational spacing at least
\(1/(64X^2)\) gives \(O(b+1)\) points for that \(a/b\).
If \(a/b\) itself is square, \(ab\) is square and factoring the
defect as a product of two positive integers shows
\(2ap-b\le b^2+4a^2\), hence \(p<34L\). Such slopes are
excluded altogether beyond that range.
Summing over \(3b<a<5b,\ b\le L\), gives **\(O(L^3)\) pairs
\((s,p)\)** per dyadic range. The argument does not use primality.
This is a cut on near-full periods, not on all middle periods
or deeper bands.

## 4. Exact cancellation of arbitrarily many negative unit packets

Complementary to #599, take fixed distinct seed primes
\(q_i\equiv-1\bmod9\) (not 19), and a prime cofactor \(k\equiv7\bmod18\)
coprime to the seed. Choose \(k\) in a fixed coprime class
also avoiding 19; the Q3 rotation and AP prime argument now
puts \(n=(k\prod q_i)^2\) in Band 2 at \(p=19\) infinitely often.
Here \(a=-2\) has order 9, \(a^{q_i}=a^{-1}\), but \(a^{q_i^2}=a\).
The actual pure seed norm factors of orders \(q_i,q_i^2\)
individually have nonsquare units \(-a^{-1}=10\) and \(-a=2\),
while their grouped product is 1. Every mixed conductor containing
a seed prime has square unit by reciprocity of its coprime part:
\(\Phi_d(a^{-1})/\Phi_d(a)=a^{-\varphi(d)}\) for \(d>1\).
The two cofactor conductors \(k,k^2\) give 5 and 18.
Thus with \(m\) seeds exactly \(2m+1\) individual local units
are negative, \(2m\) cancel in pairs, and the actual full residue
14 is negative. This is cancellation of **unit characters**, not
odd prime valuations.

Exact marked examples with one through four seed primes have
\(n=14161,866263917289,15227406777361,120616289083476481\)
at depths \(3,9,10,13\). The last has 242 conductor factors:
nine negative and 233 positive local units. As an orbit-wise
synthetic control, in \(\mathbb F_{31}\) roots 2 and 5 have
orders 5 and 3. At \(n=7^2\), one is inverted and one fixed,
giving negative unit product 15. This latter example is
synthetic, not an actual harmonic/discriminant certificate.

## Verification and first remaining obligation

Replay `python3 Yamamura/Research/check_signed_frobenius_collapse.py --limit 8000`
and `python3 scripts/verify.py`. The checker uses exact modular
polynomial norms, independently checks the quadratic coefficient
formula, scans signed shifts \(v=1,2,3,5,7\), verifies affine-slope
uniqueness on exact small data and checks all conductor factors
in the four marked anchors. The Lean module checks the signed
product identity, the opposed torus divisibilities, affine
completion and distinctness, and anchor/character arithmetic.
The resultant linkage, prime counting and phase argument are
written proofs, not a Lean endpoint.

The remaining pointwise obligation is still to find a negative
full residue or a surviving odd valuation for **every**
prescribed Q3 odd square.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.SignedFrobeniusCollapse` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,202 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.SignedFrobeniusCollapse` compiles under Lean 4.36 and is kernel-checked: signed inverse product identities, opposite torus divisibilities, affine completion and slope injectivity, inverse-mod-eight arithmetic, and the exact negative criterion input. Registered as graph node `signed-frobenius-collapse-input`. The prime bounds, linkage, and infinite-family arguments remain unformalized.
