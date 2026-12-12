# Actual upper decomposition and exclusion of silent septimal rows at 113²

[Scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7647790935).
Mathematical exploration on node `target`. Related #660, #723, #729,
#730, #731, #733 and #734. No change to target, route, graph, verifier
or workflows. The input is the actual regenerated D from #730, not
an independent or randomly generated polynomial.

## The two actual caps

Let q=113, n=q², (A=L F_n), with (L=operatorname{lcm}(1,ldots,n)).
Set (K=mathbb Q(y)), (y=zeta_q), and
[
 D=N_{mathbb Q(zeta_{q^2})/K}(A(zeta_{q^2})).
]
The absolute norm of D is the actual upper packet (W_{q^2}).
In (G=operatorname{Gal}(K/mathbb Q)) of order 112, let (H)
be its subgroup of order seven, (E=K^H) (CM degree 16), (sigma)
a generator of (G/H), and (c=sigma^8) complex conjugation.

**Order-seven cap.** Write (T_j=operatorname{Tr}_{K/E}(y^jD)).
If p has residue order divisible by seven at q, then its
decomposition group contains H. If D vanishes at a place over p,
every H translate vanishes there, so p divides both rational norms
of (T_0,T_1). Their exact bit lengths are 33,349,570 and 33,349,543
and their gcd is **1**. This excludes all q-level orders divisible by
seven, not just odd order seven. The same implication applies at a
split prime if an entire H-coset of complex branches is positive.

For perspective, all seven moments give a local complete criterion
for vanishing in the separable seven-point fibre. In a residue
splitting field, their coefficient matrix is the Vandermonde matrix
in the distinct values of y. Its determinant is a unit away from q
(the cyclotomic differences have no other prime factors). Thus all
seven vanish if and only if all seven weighted values vanish. The
same invertible evaluation matrix works modulo each power of a prime
away from q. The two actual rational norms are only a **sufficient**
test for exclusion; coprime caps need not be necessary.

**Conjugate cell cap.** Put (eta=N_{K/E}(D)).
The two exact products
[
 P_+=prod_{i=0}^{7}sigma^i(eta+ceta)=a,qquad
 P_-=prod_{i=0}^{7}sigma^i(eta-ceta)=bsqrt{113}
]
have integer coefficients (a,b). The first is fixed by (sigma),
and the second changes sign under (sigma), since the last shifted
factor is the negative of the first. The integral period-basis
coordinates give exactly (b), using the ordinary quadratic Gauss
sum for (sqrt{113}); no rational division is fitted numerically.
The absolute bit sizes are 116,723,345 and 116,723,325. Their gcd
is exactly **256**. A common zero of (eta,ceta) at the same E
place over odd p≠q would make (a,b) both multiples of p. Hence no
such common zero exists at any odd p. In particular even residue
order at q is excluded, because the decomposition group then
contains c in the cyclic group. Direct actual polynomial gcds
exclude p=2 and p=q.

Together the two cuts leave only order one. The complete below-degree
screen in #730 has no upper contact for p≤n. For p>n the actual
no-order-growth gate (#660, expanded in #730 and #731) excludes a
contact if the order grows from q to q². Therefore **every rational
prime dividing the actual upper packet splits completely already at
conductor 113²**. This statement concerns positive support of both
parities, not just odd rational valuations.

## Actual upper real parity cannot be primitive-silent

This conclusion is independent of lower overlap. At any fully
split p, an order-seven coset of real places of K lifts to two
complex H-cosets exchanged by c. At most one of those complex
cosets is active: if both contained a positive branch of D, their
paired E-place would give a common zero of (eta,ceta), which
the cap excludes. Moreover the active complex coset cannot be
entirely positive, by the two moment norms. Hence each real
order-seven coset has at least one **zero-depth** branch in
(D c(D)). In particular it cannot have seven odd branches.

At length 56 over (mathbb F_2), the primitive-silent kernel
modulo (Phi_7(T)^8) is exactly the period-eight words:
(Phi_7(T)^8=1+T^8+cdots+T^{48}). A nonempty such word has a
complete order-seven real coset. Therefore **any nonzero actual
upper real valuation parity word has a nonzero primitive component**.
This excludes the silent real-word mechanism globally at this
degree, not merely in the lower residual sector handled by #733.
The [fine-conductor consequence](q113-full-lift-silence.md)
extends the exclusion upstairs to the full 113² valuation word.
It does not say that every angular multiplier is a unit: an actual
nonzero parity word can still be killed by a zero divisor coming
from a probe. Nor does it show that there is only one contact at an
upper rational prime.

The same implication is available for any prime q with q−1 a
power of two times a single odd prime, if the corresponding
coefficient-dependent caps are verified. No uniform equality of
those caps is proved.

## A designated private prime above 50 billion

Independently reduce the actual D modulo (r=12781).
(operatorname{Res}(Phi_{113},D)=8534mod12781) is nonzero and
quadratic nonresidue. Hence an odd upper valuation occurs at some
p with ((p/12781)=-1). All such upper primes are
(1mod12769) by the decomposition result, and the earlier
all-odd cutoff covers (ple10^9). In ((10^9,5cdot10^{10}])
the exact product-tree reductions check **81,863** split
negative-symbol primes; none has upper contact. Therefore
[
 p>5cdot10^{10},qquad pequiv1pmod{12769},qquad
 left(rac p{12781}
ight)=-1
]
for at least one odd valuation of the **full** discriminant:
the full cutoff #730 proves the upper packet has entirely
private rational support. Its identity is not claimed.
The complementary positive-symbol scan checks **81,671** further
primes and also has no positive contact. Since 12781 itself is
not a split prime of the upper level, the two classes exhaust
the split progression in the interval. Together with the
4,011 smaller split primes in #730 and the order caps, this
proves **no rational prime ≤50 billion divides the upper norm**,
of either valuation parity.

## Verification and replay

- Full exact upper order calculation: 506.253 s, peak 2,539,004 KiB,
  with four independent split-prime evaluations of both moment rows
  and both conjugate products. At q=7 the same code checks the
  byte-validated independent carry and direct finite-field controls.
  The optional half-degree paired version agrees on synthetic signed
  period vectors at q=17,29,113, and independently reproduces both bit
  sizes and gcd 256 on the actual 113² even cap in 180.336 s
  (2,386,400 KiB peak RSS).
- Python 3.12.16 / FLINT 0.9.0 / SymPy 1.14.0: final exact prime
  tails in 142.744 s (negative) and 130.155 s (positive), including
  comparison of the full arithmetic sieve lists against an
  independent deterministic primality list.
- Lean 4.36 / Mathlib 4.36: eight harness tests, 4212 ordinary build jobs
  and all four kernel replays pass. Lean checks the separable moment
  linear algebra, cap divisor, real rows and wild rectangle; the large
  integer norms, sieve and number-field linkage are exact computation
  and written mathematics.

Generate the actual row with the separated commands in
[#730 at 2d0c4f71](https://github.com/porarrirr/yamamura-conjecture/tree/2d0c4f71d00f59cc4e4b91d40eb8b893feb3faea).
The exact row SHA-256 is enforced. Use the pinned projection helper
from #723 and product-tree helper from that #730 head.

```sh
git fetch origin 5548c68e8543ab396a3666d4a6a2a6a2fdbace30 2d0c4f71d00f59cc4e4b91d40eb8b893feb3faea
git show 5548c68e8543ab396a3666d4a6a2a6a2fdbace30:Yamamura/Research/check_exact_upper_primitive.py > /tmp/q113-pr723.py
git show 2d0c4f71d00f59cc4e4b91d40eb8b893feb3faea:Yamamura/Research/check_q113_upper_odd_batch.py > /tmp/q113-odd-tree.py
python3 Yamamura/Research/check_q113_upper_order_caps.py --row /path/to/actual/113-row.hex --base /tmp/q113-pr723.py
python3 Yamamura/Research/check_q113_upper_character_tail.py --row /path/to/actual/113-row.hex --helper /tmp/q113-odd-tree.py
python3 Yamamura/Research/check_q113_upper_character_tail.py --sign positive --row /path/to/actual/113-row.hex --helper /tmp/q113-odd-tree.py
python3 scripts/verify.py
```

First remaining obligation: a pointwise proof at an arbitrary
prescribed q that uses the harmonic coefficient relations, rather
than assuming coprime actual trace caps or excluding one explicit
silent stable pattern. The separate [two-axis note](two-odd-axis-silence.md)
records a conditional odd-support bound of 27 at 953²; it is not an
actual arithmetic certificate there.
