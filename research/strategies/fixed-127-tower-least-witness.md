# A fixed 127 tower with exact least local witness 47

Refs #1 (scope [7570861328](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7570861328)), #334/#407 (dyadic norm), #483 (mixed-base escape), #497/#499/#501 (prefix transport and finite grid).
Primary role: mathematical research / explicit local obstruction. No route change.

## Result

Put q=127 and n=127^(2h). The exponent h0=40356 is in the
strict third dyadic quarter. The actual discriminant is a square
over Q_p for every prime p<47 and also over Q_127, but is not a
square over Q_47. In particular this actual degree is globally
nonsquare, and 47 is the **least** local witness prime.
At p=43 the first actual conductor norm is nonsquare, although the
whole discriminant is square there. This is genuine cancellation
among rational local squareclass contributions, not an all-square
left tail. At every p<=41 and at p=127, every actual conductor
norm is a unit square. These properties recur at a positive
lower proportion on the explicit (possibly very sparse) progression
h=40356+Eu*u below. The symbol Eu is a period, not an exponent
chosen after u. This is not a statement for arbitrary h.

## Finite simultaneous factorwise test

For odd p<=n put e=floor(log_p n), m=floor(n/p^e) and
K_m(X)=m sum_(i=1..m) X^(i-1)/i in F_p[X] (monic).
Then p^e F_n = (X K_m/m)^(p^e) mod p. For d=q^j, j>=1,
the rational conductor norm of the normalized F_n therefore has
the same local squareclass as

    Z_j=Res(K_m, Phi_(q^j))
       =Norm_(F_p[X]/K_m)/F_p [ Sum_(i=0..q-1) (X^(q^(j-1)))^i ].

For the bridge, resultant reciprocity has no sign because
phi(q^j) is even, the norm of X is 1 in the cyclotomic ring,
and both the factor m and the factor L_n/p^e appear to even
degree. Frobenius does not change a scalar in F_p. If Z_j is
nonzero, the actual norm is a unit and Hensel gives its bit.
When m=1 the empty norm is 1. Repeated K_m is allowed: the
finite algebra norm is the determinant of multiplication, not
a product over only distinct roots.

Advance w -> w^q starting at w=X mod K_m, and at each state
evaluate the short q-term geometric sum via binary composition.
Once a state repeats all following norm residues cycle; the
first wrong sign may also terminate a test. At the displayed
degree every odd prime <=41 is in band 1 except:

| p | m | Complete norm sequence before the first repeated state |
|---|---|---|
| 3 | 2 | 1 |
| 13 | 3 | 1,1,1,1,1,1 |
| 19 | 2 | 1 |
| 37 | 2 | 12,34 |

Both 12 and 34 are squares modulo 37. This certifies all
80,712 actual conductor factors at these primes, not only
low conductor levels. It also certifies all levels at these
same bands throughout the fixed tower. At the wild prime
127 we always have e=2h and m=1, hence X^n reduction and unit
norm 1 after scaling; no separability at 127 is assumed.

## Two total-sign calculations, and cancellation at 43

Writing G_n=(X^n-1)/(X-1), the actual discriminant of the odd
square degree has squareclass that of Res(G_n, p^e F_n).
In the leading approximation its class, provided the reduction
is nonzero, is represented by Res(K_m,G_n) mod p. The omitted
scalar m occurs to degree n-1 even, the monomial is innocuous
because G_n(0)=1, and the sign in resultant reciprocity is
again even. Thus the calculation gives a *representative* of
the normalized squareclass, not an unnormalized exact residue.

The exponent can be reduced modulo
T=p^a lcm_(1<=j<=m-1)(p^j-1), with p^a>=m. Indeed X^T=1
mod (X-1)K_m: nonzero roots have degree at most m-1 and raising
to p^a annihilates nilpotents even at a repeated root X=1.
Then G_T=0 mod K_m by polynomial cancellation before reducing,
which proves periodicity of G_n. The checker also verifies
(X^T,G_T)=(1,0) directly in the quotient.

At p=43, (e,m)=(103951,33), the total representative is 4.
But the first conductor has representative 37, a nonresidue
modulo 43. Since the total is a unit, every factor is a unit at
this prime, and at least one other conductor must carry the
same nontrivial unit bit. At p=47, (e,m)=(101550,4), the total
representative is 35, a nonresidue. The discriminant formula is
disc(F_n)=(-1)^(n(n-1)/2) n Res(G_n,F_n); the sign and n
are rational squares in these degrees. Scaling the second
argument by p^e multiplies the resultant by the square
p^(e(n-1)). Equivalently, one can scale by L_n in each
cyclotomic component and the omitted total scalar is a square.

## The dyadic local check

For strict Q3, let k=floor(log_2 n), H=2^(k-2). At k>=3,
2^k F_n is congruent mod 8 to P(X^H) where
P=4X+2X^2+4X^3+X^4+4X^5+6X^6. On primitive odd-order roots,
the H-th power permutes the roots. Write
P=X^4(1+2C+4D), C=X^(-2)+3X^2, D=X^(-3)+X^(-1)+X.
The norm mod 8 is 1+2Tr C+4Tr D+4e_2(C); the initial
monomial has norm 1. Here Tr C=4c_d(2), Tr D=c_d(3)+2c_d(1).
Modulo 2 the C values agree within each inverse pair, so
cross-pair terms in e_2 vanish. Within a pair the contribution
is the sum of the fourth powers of its two roots, hence the
total is c_d(4) mod 2. For d=q^j prime to 6,
c_d(3)=c_d(4)=mu(d), and the norm is 1 mod 8. The change
from 2^k F_n to L_n F_n contributes an odd scalar to an
even power, also 1 mod 8. This recovers the #334/#407
argument for the entire pure tower, including h0.

## Recurrence and verification

Let Eu be the multiplicative order of q² modulo T_43*T_47,
with T as above and p^a the smallest power >=m. The checker
proves these periods are prime to q. For h=h0+Eu*u, the
rational sign representatives at 43 and 47 persist whenever
the leading bands do. The small-prime conductor tests are
already uniform in j; no additional periods are needed.
For each of the 15 primes 2 through 47 the checker gives
an integer B_p with both multiplicative window margins
strictly bigger than 1+(p-1)/B_p, hence bigger than p^(1/B_p)
by concavity. Apply #501's difference count to
(2 Eu log_p(q))_p to preserve all bands and strict Q3.
For each H>=0 at least ceil((H+1)/32854973381676693318786931082029363200)
parameters u in [0,H] have the same least local witness and
factorwise claims. This explicit lower bound is on the
specified period progression; it is not an estimate of the
actual density, and certainly is not a universal selector.

Replay: `node Yamamura/Research/check_127_silent_pool.js`.
PASS in hosted V8: 15 exact phase windows, square residues
on the complete small-prime quotient state traces, two total
representatives checked by determinant and an independent
Euclidean resultant, and the first-conductor 43 nonresidue.
No huge integer discriminant or resultant was evaluated.
The phase search only suggested h0; all recorded checks are
exact and independent of rounded logarithms. Lean, cache,
Lean 4.36.0 compiles `Yamamura.Research.Tower127SilentPool` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.Tower127SilentPool` and `Yamamura.Target`; import/axiom audit clean).
First formal goal: quotient geometric period, then the
norm identities in repeated monic quotients. First remaining
mathematical gap: selecting a non-silent prime for each
prescribed exponent (and beyond the pure 127 tower); 47 is
not asserted to work outside the resulting template.

## Lean verification status

`Yamamura.Research.Tower127SilentPool` compiles under Lean 4.36 and is kernel-checked: exponent geometric period cycling, quotient evaluation bridges through repeated monic quotients, and exact local sign certificates — `35` a nonresidue mod 47 (least witness), `37` nonsquare mod 43 with square complete discriminant `4` (the cancellation control), silent pool dimensions. Registered as graph node `tower-127-silent-pool-input`. Witnesses for every prescribed exponent remain unformalized.
