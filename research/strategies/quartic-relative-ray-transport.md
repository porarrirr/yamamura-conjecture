# Quartic propagation of the inverse-depth defect and its rational limit

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7656142932).
Fixed target; exploration only. Related to #719 (mod-four orientation),
#756 (quadratic-blind defect), #825 (quadratic unit transport), #826
(odd-square fibre parity), and #827 (inverse leading-unit transport).
The pairing here retains **mod-four inverse differences**, including an
even difference that ordinary quadratic probes miss.

**Uniform result.** A mod-four inverse-depth word at an odd unramified
prime can be reproduced as a quartic residue word at infinitely many
distinct completely split, stationary-free rational primes. This holds
simultaneously for both orientations, or for an arbitrary finite sum of
such words. But if the entire word is transported from sources where
the rational discriminant is locally square, **every complete mirror
is also rationally square at its prime**. A partial word can admit both
scalar outcomes; the exact criterion is membership of the scalar
Kummer class in the selected subgroup.

**Actual example.** At \(3579^2,p=19\), the two order-3/order-9
orientations give inverse depths \((1,1)\) and \((2,0)\) at the same
inverse pair. The rational discriminant is locally square. At 27361
and 75169, the *entire* raw relative word of orders 3 and 9 is
identical, but the full discriminant is respectively nonsquare and
square at these primes. Four further exact rows prove that all four
raw packet ratios are independent modulo fourth powers, and the full
scalar class is independent of them. Thus this is not a finite-sample
suggestion of independence.

## 1. Word transport by Kummer theory

Take a finite Galois cyclotomic field \(L/\mathbb Q\) containing \(i\)
and all roots involved in the selected packets; adjoining \(\zeta_{32}\)
is allowed. Use the usual complex conjugation \(c\).
For finitely many \(B_j\in L^\times\), put \(u_j=B_j/c(B_j)\), so
their phase group is
\[
 W=\langle [u_j]\rangle \ \subset\ L^\times/L^{\times4}.
\]
A choice of place \(P\) gives the character
\(\lambda_P([u])=i^{v_P(u)}\); a fourth power has valuation divisible
by four. Here \(v_P(u_j)=v_P(B_j)-v_{cP}(B_j)\), so it is the
oriented depth difference. One can use any character \(W\to\mu_4\)
instead, including one from a local quartic Hilbert pairing and finite
products of characters. In that case it is still required to factor
through fourth powers.

Every such character is realized at infinitely many rational primes
\(r\) completely split in \(L\), with a choice of oriented prime
\(\mathfrak R\) above \(r\). First apply the Kummer pairing to
\(E_0=L(\sqrt[4]{u_j}:j)\): a character is an automorphism in
\(\operatorname{Gal}(E_0/L)\). Extend it to the normal closure
\(E/\mathbb Q\). Its restriction to \(L\) is the identity. By Chebotarev
choose an unramified \(r\) in that conjugacy class, and choose a prime of
\(E\) above \(r\) whose arithmetic Frobenius is the specified
representative, not just a conjugate. At good such primes
\[
 \left(\frac{u_j}{\mathfrak R}\right)_4
 :=u_j^{(r-1)/4}\bmod\mathfrak R=\lambda([u_j])\bmod\mathfrak R.
\]
This follows by reducing the quotient of Frobenius on a fourth root
by that fourth root. The finite set excluded for integrality can
include all stationary primes of all packets and any requested
cutoff. No claim is made about the first such prime. See
[Milne, *Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf)
for Kummer and Hilbert symbols, and
[MIT 18.785, Lecture 28](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf)
for the Chebotarev theorem and the ray-class correspondence.

### Direct real ray-class construction for the valuation characters

This also follows from quartic Hilbert reciprocity with a probe supported
on **one** auxiliary real prime. Put \(M=L^+\); then \(L=M(i)\).
A contributing odd \(P\ne cP\) lies over a real prime
\(\mathfrak p\) split in \(L/M\). If \(P=cP\), its valuation difference
is zero. At each selected split pair choose a real unit residue at
\(\mathfrak p\) with fourth character \(i^k\) at \(P\). This is possible
because its residue field is the same as at \(P\) and contains \(\mu_4\).
At all other primes supporting any \(B_j\) or \(c(B_j)\) impose residue 1,
and impose 1 modulo \(32\mathcal O_M\). CRT supplies these residues,
and an arbitrarily large positive rational integer in the modulus
makes the representative totally positive.

Take a prime ideal of residue degree one in the narrow ray class of the
representative's principal ideal. The ray class prime theorem supplies
infinitely many: higher-degree prime ideals have sublinear count by
absolute norm. This prime has a totally positive generator \(t\) with
the prescribed residues. Its rational norm is a prime \(r\equiv1\bmod32\);
\(M/\mathbb Q\) is Galois, so \(r\) splits in \(M\), and it splits in
\(L=M(i)\). Choose \(r\) outside all the stationary support.

Apply the quartic Hilbert product formula to \((B_j,t)\) in \(L\).
At each selected pair the two tame terms combine to
\(i^{k(v_P(B_j)-v_{cP}(B_j))}\), since the two quartic symbols on a
real unit are conjugate. At the auxiliary pair, \(t\) is a uniformizer
and \(B_j\) is a unit, giving the inverse of the quartic character of
\(B_j/c(B_j)\). All other odd terms are trivial, either by the
unit-unit formula or by the prescribed residue 1. The dyadic terms are
trivial by Hensel's lemma: \(t=1\bmod32\) gives
\(v(t-1)>2v(4)\), hence \(t\) is a fourth power locally. Archimedean
places of \(L\) are complex. This proves the same formula directly in the
tame convention with unit character to the valuation of the first argument.
Inverting the Hilbert convention inverts both sides of reciprocity and
leaves the residue conclusion unchanged.

## 2. Complete transport cannot rescue a rationally square source

Let \(n=s^2\) odd, \(A=L_nF_n\). The rational discriminant \(D\) is
square-equivalent to
\[
     D_0=\prod_{x^n=1,\ x\ne1} A(x)
\]
by the derivative resultant and the square factor \(n L_n^{1-n}\).
All factors are nonzero, by the positive-coefficient equality argument
for \((1-X)F_n(X)\) used in #826. Let \(x\) range over one representative
of each inverse pair of nontrivial roots. Then in the multiplicative
group of \(L\),
\[
 D_0=\left(\prod_x A(x^{-1})\right)^2
                     \prod_x \frac{A(x)}{A(x^{-1})}.
\]
Consequently the **scalar class** \(c_D=[D^2]=[D_0^2]\) modulo fourth
powers is the square of the product of all paired ratio classes.
The same formula works using the merged polynomial from #826 and its
upper roots, since its rational norm has the same squareclass.

At a completely split good \(r\) in \(L\), \((D/r)\) equals the fourth
character of \(c_D\). This has two implications.

1. **Complete lock.** Transport of the full ratio word forces the scalar
   outcome \(\lambda(c_D)\), the square of the product of transported
   phases. In valuation transport with source places above odd
   rational primes unramified in \(L\), for
   coefficients \(k_\ell\bmod4\), the outcome is
   \[
       \left(\frac{D}{r}\right)=
       (-1)^{\sum_\ell k_\ell v_{p_\ell}(D)}.
   \]
   This equals the parity of the sum of the inverse differences
   \(v_P B-v_{cP}B\) in the simplest one-source case. More generally
   **any** character factored through a completion at a source
   where \(D\) is a local rational square evaluates \(c_D\) to 1
   (it is a local fourth power). Combining any number of those
   local characters cannot rescue the complete mirror. If a local
   source already supplies an odd rational valuation, its
   stationary-free nonsquare unit mirrors are genuine but are not
   a new pointwise selector for that degree. For a local uniformizer
   character at an unramified source of residue degree \(f\), the
   scalar outcome instead reads the \(f\)-th power of the quadratic
   sign of the normalized rational unit: the sign term in the tame
   symbol is trivial for \(D^2\), and its unit part is the square of
   that rational unit. Even \(f\) hides the sign.
2. **Partial lock exactly.** If only the subgroup \(W\) is prescribed,
   the scalar is determined when \(c_D\in W\). If \(c_D\notin W\),
   it has order two and \(W+\langle c_D\rangle\) is a direct product.
   Extend the prescribed character by either sign at \(c_D\);
   Section 1 gives infinitely many companions with either rational
   outcome. This converse works also if the original \(W\) was not
   Galois invariant: extend an automorphism to the normal closure
   and select the oriented prime. If \(W\) is Galois invariant then
   the two choices have equal density even up to common
   orientation at rational primes, by the equal sizes of the two
   conjugacy orbits.

There is a common obstruction even to combining nontrivial projections
at different conductor levels. In the abelian cyclotomic Galois group
let \(J\) be its odd-order Hall subgroup. If a selected Kummer generator
is killed by the group-sum map for **any** odd subgroup \(H\), it is
also killed by \(\sum_{\sigma\in J}\sigma\): factor the latter sum into
\(H\)-cosets. Thus a subgroup generated by any collection of such
projected generators is killed by this one common sum, even after
pulling words to a common cyclotomic field. The nonzero rational
order-two class \(c_D\) is fixed by every element of \(J\) and is
unchanged by the sum, because \(|J|\) is odd. Hence this projected
subgroup cannot contain \(c_D\). Conditional on \(c_D\ne1\), every
compatible projected word still has both scalar signs; the projected
data on their own do not prove that condition.

Membership here is in the **multiplicative fourth-power quotient**,
not linear independence of a list of Legendre symbols. Also \(c_D=1\)
iff \(D\) is a square in \(L\), not necessarily already over
\(\mathbb Q\); a rational nonsquare with its quadratic field inside
\(L\) is invisible at completely split primes. To prove a uniform
rational witness using the partial converse one must first prove
\(c_D\notin W\) or force a negative value on a scalar class already in
\(W\). The existence of a freely transported phase defect alone does
neither.

## 3. A locally square site with two distinct orientations

Take \(n=3579^2\) in strict Q3. The complete stationary contact set at
\(p=19\) is the order-3 root 7 and the order-9 root 17. Their depths
are 1 and 1 and their first units are 4 and 18. The regular norm
modulo 19 is 18, giving full normalized unit 4, a square.
At a place with \(\zeta_9=17\bmod19\), let
\[
 B_+=A(\zeta_9)A(\zeta_9^3),\qquad
 B_-=A(\zeta_9)A(\zeta_9^{-3}).
\]
Here \(17^{-3}=7\bmod 19\). The inverse-pair depths are \((1,1)\)
for \(B_+\) and \((2,0)\) for \(B_-\); both norms are **identical**
because the lower product is conjugated. Over ninth-root exponent
representatives \(1,2,4\) the inverse-difference rows modulo 4 are
\((0,1,3)\) and \((2,3,1)\). In general if upper depths are \(u,v\)
and lower depths \(a,b\), reversing the lower term changes the
difference by \(2(a-b)\), nonzero mod four precisely when the lower
parities are different. This confirms the gap-two phenomenon in the
actual coefficients, not just a synthetic parity table.

At \(r=27361,30241,75169\), all \(r=1\bmod288\), the simultaneous
quartic word of those two orientations is exactly the above pair of
rows (for the certified choices of \(\zeta_9,i\bmod r\)). No
stationary root of *any* conductor occurs at these primes.
The full normalized discriminant units are respectively \(4003\),
\(15842\), \(18940\), with signs \((-1,+1,+1)\).
The 27361 prime is another genuine rational witness for this
degree, independently of 7 and 937 from #826.

## 4. Full raw independence of the two tested packets

Over \(L_0=\mathbb Q(\zeta_{288})\), use the four raw ratios
\(A(\zeta_9^a)/A(\zeta_9^{-a})\) for \(a=1,2,3,4\); the
representative 3 belongs to the lower packet. They include, up to
inversion, every such inverse pair in conductors 3 and 9.
At 27361 and 75169 their **entire** row is \((1,0,3,0)\) with the
stated orientations, exactly the raw valuation row from 19.
Their scalar signs differ, so \(c_D\) is outside the subgroup of
these four ratios. The 30241 raw word is \((3,2,1,2)\), a shift by
2 that preserves both orientation rows but does not preserve the
entire raw word.

Moreover at \(577,6337,8353,13249\) the four raw rows are
\[
 \begin{pmatrix}3&0&1&3\\2&3&1&3\\0&1&2&2\\3&2&1&0\end{pmatrix}.
\]
The determinant is odd. Evaluating a putative fourth-power relation
at these four good primes therefore forces all exponents zero mod
four. The relative subgroup is exactly \(C_4^4\), and adjoining the
scalar class gives \(C_4^4\times C_2\). These groups are Galois
invariant: conjugation permutes the raw ratios up to sign of the
exponent, while the scalar class is rational. Thus **every** raw
order-3/order-9 word, not just the row from 19, has companions
of both rational signs, with equal density among the fully split
primes realizing its orbit. This does not assert either sign for
the complete word including all conductors of \(3579^2\).

As a complete-word control, \(n=9\) (not Q3) has fully split mirrors
2593 and 32257 of odd source depths at 1531 and 3137311; their
full normalized units are nonsquares. The mirror 19009 of the sum
of those two nonzero words has square unit 18713. The independent
direct product of all eight values agrees with the resultant.

## 5. The six omitted rational packet signs are independently free

The degree is \(9\cdot1193^2\), with 1193 prime. Write \(W_d\) for the
stationary norm over primitive order-\(d\) roots and \(c_d=[W_d^2]\)
modulo fourth powers. Outside orders 3 and 9 the six orders are
\(1193,3579,10737,1423249,4269747,12809241\).
At ten more completely split primes of \(L_0\), all stationary-free,
the four raw relative phases reduced modulo two together with the
six signs \(\left(\frac{W_d}{r}\right)\) give the following binary rows
(a 1 denotes the negative sign in a scalar column):
\[
\begin{array}{r|c}
110017&1000010100\\
110881&1101100111\\
113761&1001101010\\
114913&1101011101\\
115201&0011000001\\
115777&0100000001\\
116929&1001000111\\
118081&1010110111\\
118369&1011100010\\
123553&1101000100
\end{array}
\]
They have rank ten. In a fourth-power relation among the four raw
ratios and the six \(c_d\), squaring kills the \(c_d\) and forces all
four raw exponents even, by the order-four independence of Section 4.
The ten-row rank test then forces their halves and all six scalar
coefficients to be zero modulo two. Therefore their joint subgroup is
**\(C_4^4\times C_2^6\)**. The two remaining packet classes \(c_3,c_9\)
are the independent doubles \(2y\) and \(2(x_1+x_2+x_4)\) in the raw
subgroup, with \(y\) the representative of order 3. In particular
all eight rational packet squareclasses of this actual degree are
independent, and **every** raw order-3/order-9 word has companions
with **every** combination of the six omitted packet signs.
For any such fixed word (up to orientation) the 64 combinations have
equal relative density. Nor does this say their *valuation*
patterns are arbitrary: all auxiliary primes here are stationary-free.

The check does not construct a cyclotomic polynomial of degree
comparable to \(n\). If \(e\mid n\), first evaluate the product over
all nonidentity \(e\)-th roots via the regular resultant of the
single actual leading band \(H_b\) with \((X^e-1)/(X-1)\);
reduce the latter modulo \(H_b\) by modular powers. The eight
primitive-order products then follow by Möbius inversion on the
\(3\)-by-\(1193\) exponent grid. The degree prefactor is even at
every packet, so normalization does not affect its sign.
The independent Euclidean recurrence checks these reduced resultants.

## Verification and first missing step

From the repository root:
~~~sh
python3 Yamamura/Research/check_quartic_ray_transport.py --scan
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~

The Python 3.12.16/SymPy 1.14.0 checker verifies complete stationary
contact sets by a modular gcd, recomputes full unit resultants by an
independent signed Euclidean recurrence, and verifies the residue
words and their rank. The optional search replays all eligible split
primes through 30241 (35) for the two orientation rows and through
75169 (78) for the entire raw word. No cutoff is used in the written
Chebotarev or ray-class theorems. Lean 4.36 proves the flip identity,
the rational pair-product and scalar lock algebra, the weighted parity
identity, and scalar independence from two matching characters; it
checks exact rank ten and phase arithmetic. Number fields, reciprocity,
harmonic modular assembly and Chebotarev are written proofs.

The first missing rational obligation is to prove a scalar-sensitive
constraint from actual harmonic coefficients at **every prescribed**
strict-Q3 odd square. Quartic relative evidence by itself is provably
not enough at a square source, even if the arrays from all conductors
are transported. The novel companion at 27361 is a verified example,
not a proof that the partial subgroup stays independent uniformly.
No Target, Result, proof graph, workflow, or verifier change; no merge.
