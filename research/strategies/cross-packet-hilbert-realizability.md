# Which cross-packet Hilbert words can a rational correction realize?

Exploration for #1 (target, strict-Q3 odd squares), after #841–#842.
This concerns two genuinely different packet norms, not two elements
of one quadratic norm fibre. It classifies the freedom of a *rational
multiplier*. It does not give the same freedom to a prescribed
multiplier built from the harmonic coefficients.

## Simultaneous patching, including all unlisted places

Fix nonzero rational numbers A_i, for any finite number of indices.
A finitely supported table of desired bits e_{i,v} has the form
e_{i,v}=bit((A_i,x)_v) for one rational x≠0 if and only if:

1. Every column is locally feasible: at v some x_v in Q_v× realizes
   all its bits simultaneously. Equivalently the column annihilates
   every F₂ relation among the local squareclasses [A_i]_v, by
   nondegeneracy of the local quadratic Hilbert pairing.
2. Every row has even total parity.

Necessity is the local pairing and Hilbert reciprocity. For sufficiency,
include 2, infinity, all odd primes dividing squarefree representatives
of any A_i, and all designated bits in a finite set S. At each finite
p in S choose a realizing x_p; let e_p∈{0,1} be its valuation parity.
Choose the sign of m=±∏_{p∈S, finite}p^{e_p} to match x_infinity.
Choose a positive auxiliary prime l outside S such that l matches the
unit part of x_p/m up to square, modulo p at odd places and modulo 8
at 2. This prescription means the ratio after removing its even
valuation; the units are invertible, so the Chinese remainder theorem
and [Dirichlet's theorem](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf)
give l. Then x=ml matches the local classes on S, and all symbols off
S∪{l} are trivial because both inputs are units at odd primes.
Reciprocity applied to each row shows that all symbols at l are
trivial as well. In particular, the extra prime is a construction
device, not an uncontrolled extra site. For the local Hilbert facts see
[Serre, A Course in Arithmetic, Ch. III](https://link.springer.com/book/10.1007/978-1-4684-9884-4).

## Exact correction rule for two packets

Set D=AB. Fix a realizable watched word alpha_v=bit((A,x)_v) while
changing or replacing the multiplier x. A candidate full word
gamma_v=bit((D,x)_v) is realizable with that **same** alpha exactly when
it has even total parity and:

- if B is square at v, gamma_v=alpha_v;
- if [A]_v=[B]_v, gamma_v=0;
- otherwise gamma_v can be chosen arbitrarily.

Here alpha_v is already zero wherever A is square. The statements are
compatible when both A,B square. Indeed the B-row is alpha+gamma;
the local classes A and B are independent whenever both are nonzero
and different. If A is square and B is not, only the B-row contributes.
These are all cases, at 2 and infinity as well as odd p. The two rows
are balanced by hypothesis, so simultaneous patching applies.

Thus a negative watched bit at a locally square collision with
[A]_v=[B]_v≠0 necessarily survives in the **other packet** but vanishes
from the full word. For the full word the forced negative set is exactly
F={v:B locally square and alpha_v=1}. If |F| is even, no free negative
place is needed; if odd, any one eligible free place suffices.

If B is nonsquare over Q and the rational classes of A and B differ,
there are arbitrarily large angular-only choices for that extra place:
take p away from 2AB with (A/p)=+1, (B/p)=-1. The character for B is
nontrivial and, if A is nontrivial, independent of the character for A
(use the common residue modulus for the two quadratic characters).
There is an invertible residue class giving the desired pair of
values, and Dirichlet gives arbitrarily large p. Here D is a nonsquare
unit, not a locus of odd valuation. Consequently, keeping one complete
packet row and imposing only bilinearity and reciprocity cannot force
any extra odd-depth site beyond F. This is not a prohibition on
arguments that control the multiplier itself.

## Actual tests

At strict-Q3 n=25 let A and B be the order-5 and order-25 norms of
the LCM-cleared harmonic polynomial evaluated by exact resultants.
A and B have the same nonsquare unit class at 3; at 11, A has depth 1,
B is a square unit. At 7 and 73, A is a square unit, B a nonsquare unit.
Two full integer CRT certificates keep the entire A-row negative
exactly at {3,11}. The full row is {7,11} or {73,11} respectively;
both ways, the additional negative bit is at depth zero. The auxiliary
prime has 253 decimal digits and no negative bit; FLINT proves
primality and the checker independently computes both symbols there.
Outside the listed points it suffices to certify x≡1 modulo the
whole remaining cofactor of AB, without factoring it.

For actual strict-Q3 n=3^21030, take A the order-9 packet, B all
other critical packets. Exact short ledgers verify v(A)=v(B)=1
at both 19 and 109, while D is locally square at both. The order-9
normalized units are 9 and 37, respectively, using p-power scaling
which differs from LCM scaling by a square unit in each packet.
At 19 the other contact is order 3; at 109 it is order 27.
For the particular prescribed watched word {19,109}, the theorem
gives a rational multiplier whose **entire** full word is empty.
It keeps both shared odd sites in the watched row and in the
compensating row; neither survives in the full row. This is an
existence theorem about the correction, not a claim that the
discriminant is square or that the original root-dependent probe had
this word. The same degree has a separate rational nonsquare at 13
(#812). The checker pins and calls the existing exact local ledger;
it does not claim independent derivation of the tower arithmetic.

```sh
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 Yamamura/Research/check_cross_packet_hilbert_table.py
curl -fLsS https://raw.githubusercontent.com/porarrirr/yamamura-conjecture/d1fc9848271dce99030954a92743ddfa81e4df44/Yamamura/Research/check_split_quadratic_depth_ledger.py -o /tmp/ledger812.py
python3 Yamamura/Research/check_cross_packet_hilbert_table.py --ledger /tmp/ledger812.py
```

Lean 4.36 verifies the six-bit local relation table with both target
bits (all 256 cases) by kernel reduction; the rational patching,
reciprocity, analytic theorem and actual norm computations are not
claimed as Lean theorems.

First remaining mathematical obligation: obtain a root-dependent
constraint that proves F nonempty at a prescribed degree (without a
known witness), or binds the multiplier so tightly that the freely
movable angular companions cannot balance it. Purely rational
rebalancing cannot discharge that obligation.
