# Two distinct 109-inert odd-valuation primes at 327²

Refs #1, [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7577519051),
#260/#267, #508, #535–#539. This is a factorization-free application
of the collision cut, not new degree coverage or a universal selector.

Let n=9q² with q an odd prime other than 3, let L=lcm(1,…,n),
and set R_d=abs Res(Φ_d,L F_n) for d|n and d>1. Fix X≥n and,
for each of d=3,9, remove the full prime powers of primes up to n
from R_d, giving U_d. Suppose that:

* the q-symbols of both U_3 and U_9 are −1;
* gcd(U_3,U_9) has no q-nonresidue prime divisor;
* no q-nonresidue prime r in (n,X] with r≡1 mod 3 divides either U_d.

Then there are two distinct primes r>X with (r/q)=-1 and odd
valuation in the actual discriminant, one coming from each of R_3,R_9.

Indeed, each negative symbol gives an odd prime valuation, and an
odd prime norm exponent at d=3 or 9 requires odd residue degree,
so r≡1 mod 3. The gcd condition makes the other low conductor's
valuation zero at this prime. Every other nonidentity conductor d|n
is divisible by q, and at r>n the residue degree ord_d(r) is
divisible by ord_q(r); the latter is even because (r/q)=-1.
Thus all outside exponents are even individually. The product of
the absolute integral norms has the discriminant's squareclass at
odd square n: the scaling is L^(n−1)/n and the sign is positive
(compare #539). When the two angular signs are both negative, the
total upper 109-symbol is positive; the split of the collision
graph is therefore essential for this angular argument.

## Actual input

For n=106929=327²=9·109² use X=100,000,000. Exact data:

| conductor d | prime-supported part at p≤n | bit length of U_d | U_d mod 109 |
|---|---:|---:|---:|
| 3 | 13·19 | 308664 | 2 |
| 9 | 1 | 926018 | 69 |

Both upper parts are coprime, and each residue has Euler symbol −1
(the fourth-power character of each is 33 modulo 109). An exact
gcd with L verifies the low support and removes any doubt about
additional powers of 13 or 19; the residual parts are both
coprime to L. Batched exact prime-product gcd excludes all 1,438,515
eligible primes in (n,100,000,000]. None of #508's three explicit
odd-valuation primes is a 109-nonresidue, so these are **two
additional** distinct witnesses beyond those three. No claim is
made that the new primes have been located. Their existence is
independent of the signed cubic replay in #508.

The computation folds the genuine LCM-cleared coefficient vector
once modulo X^9−1, then forms two exact small-dimensional integer
resultants. At #508's three primes an independent modular inverse
sum from the original coefficients reproduces each norm residue.
The prime scan filters by the necessary residue-degree condition,
not by an assumed split condition at conductor 9: the classes
4 and 7 modulo 9 are included. The Lean module proves the general
coprime-block valuation step and the finite angular arithmetic.
It does not recompute the large resultants or the prime census in Lean.

Replay:

```sh
python3 Yamamura/Research/check_angular_collision_cap.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

Dependencies of the exact replay: python-flint 0.9, SymPy 1.14.
The unresolved step is to guarantee a negative collision component
for arbitrary Q3 odd squares, or an alternative all-degree witness.
This example shows that a detector prime need not detect the total
unit, and a complete high-conductor norm need not be evaluated.

## Lean verification status

`Yamamura.Research.AngularCollisionCap` compiles under Lean 4.36 and is kernel-checked: the distinct upper witnesses theorem — coprime blocks with negative character each supply a distinct odd-valuation prime, and square arithmetic at `327²`. Registered as graph node `angular-collision-cap-input`. The exact batched gcd census, large resultant computation, and the general `n = 9q²` transfer remain unformalized.
