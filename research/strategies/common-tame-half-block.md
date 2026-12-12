# Peel a common good half from both actual collision forms

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7650321615), following #693, #697 and #772. Exploration only; the fixed target is untouched.

## One rational decomposition works at every prime above the degree

Let n=s²>1 be an odd square, h=(n−1)/2, L=lcm(1,…,n).
Use the two actual cyclic Hankel forms U,V from #693 on the
basis 1,X,…,X^(2h−1). Remove the **same subspace**
S=span(X,…,X^(h−1)) from both. Write E_U,E_V for their
restrictions and T_U,T_V for their Schur complements in
the complementary coordinate order 1,X^h,…,X^(2h−1).
Each T is of order h+1. For any p>n, these definitions
give the two exact cases concurrently, not one form chosen
according to its boundary residue.

In reverse order X^(h−1),…,X the two restricted moment
matrices are the Jacobi moment matrices for weights
(1−t)^2 and t(1−t), respectively multiplied by L and −L.
There is **no** rank-one constant-term modification:
none of these basis index sums is zero or wraps around n.
The determinant and monic norm formula of #772 shows
that all numerator and denominator factors of det E_U
and det E_V have prime divisors at most n. Thus E_U
and E_V are unimodular over R=Z[1/n!]. Over R the block
triangular square-completion change of basis
`(x,y) -> (x-E^(-1) F y,y)` gives E ⊥ T with T=K−FᵗE^(-1)F.
Consequently **the same two rational T matrices are integral
over Z_p for every p>n**. The entire corank of each original
form over F_p is the corank of its reduced matrix, and the
kernel correspondence preserves the complementary coordinates.

This also transfers the **complete above-degree collision
support** of each original form to the last adjugate column of
its T. For corank ≥2 the column is zero, for corank 0 it is
nonzero, and when corank is exactly 1 its null line has
nonzero last coordinate. For the last assertion use the
monic null-line generator G/g of #693 for the full form:
the full last coordinate belongs to the complement, and
the block transformation leaves it unchanged. A symmetric
corank-one matrix has adjugate a nonzero multiple of the
outer square of its null vector. Therefore clear only
denominators supported on primes ≤n, then take the gcd of
the last adjugate column of either residual matrix and strip
its ≤n primary part. The result detects exactly the complete
above-degree collision set without prime factoring, not a
finite-prime search. This is an alternative to the scalar jet,
not yet an arithmetic restriction on which T values occur.

## Explicit correction even at primes at most n

The peeled forms over Q have the following squareclass
diagonals for j=0,…,h−2 (from the Jacobi norms with alpha
0 and 1, respectively):
```
E_U :   L (2j+3)
E_V : − L (j+1)(j+2)(2j+3).
```
This specifies the two corrections solely using small factors.
For any odd p at which the full discriminant is a local square,
orthogonal sum multiplicativity gives the exact identity
```
eps_p(B) = eps_p(T_B) eps_p(E_B) (det E_B, -1)_p.
```
Indeed the cross symbol is (det E_B,det T_B) and
det T_B has the squareclass of det E_B there. Thus over the
complete collision set, under the user's local-square hypothesis,
each original Hasse product equals the corresponding product
on the reduced forms times the **explicit** restricted Hasse
product for E_B ⊕ <−1>. This last factor can be evaluated by
the factor-free Jacobi formula of #772 using the displayed
diagonals. At p>n all displayed lines are units, so the
correction is +. In fact at those primes even valuation of
the full determinant already suffices for correction +,
whether or not its angular unit is a square.
At primes ≤n the correction must be retained; there is
no assertion of rank transfer there.

## Two inexpensive boundary selectors

For the full leading order-h minors of U,V, set
`O=3·5·...·(2h+1)`, `a=s binom(2h,h−1)`,
`b=s binom(2h,h)`. Their rational squareclasses are
respectively `O (1+a²)` and `O[(h+1)−h b²]`: use h even,
the monic Jacobi product and the rank-one update from #772.
The rational squares relating these expressions to the
determinants are p-adic units at p>n (the factorial factors
and h+1 have only small primes). Hence:

* if p>n and p≡3 mod 4, the U order-h leading minor is a unit;
* if p>n and (n²−1 | p)=−1, the V order-h leading minor is a unit:
  a zero would give (h b)²=h(h+1)=(n²−1)/4 in the residue field.

In these sectors the corresponding remaining block has order
h instead of h+1. For every p>n at least one of these halves
is invertible by the independent binomial cross-factor
identity of #772, including when neither quick selector applies.

## Verification and remaining goal

```sh
python3 Yamamura/Research/check_common_tame_half_block.py
python3 scripts/verify.py
```
Exact rational controls at degrees 9,25,49,81 build both
full Grams independently of the reduced forms, compare their
determinants, ranks and Hilbert signs at the marked odd
places, and verify complete above-degree collision support
by the half-order last adjugate columns. At 25, p=31 is
a corank-two collision in both reductions; p=4572551 is
an isolated corank-one control and not counted. Tests
include prime factors of the explicit boundary terms.
Lean covers the general kernel correspondence and the two
field guards; the moment computation and Hasse bridge are
written arguments.

Remaining: prove a constraint on the two **residual** forms
of the actual polynomial, sufficient to rule out the corrected
(−,+) products with locally square discriminants everywhere,
or prove a separate nonsquare witness pointwise. A dimension
reduction and exact support recovery do not establish that.
