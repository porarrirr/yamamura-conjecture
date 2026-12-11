# A single two-coefficient collision integer, including degree primes

Refs #1, [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7639340148), #693, #695, #696. Exploration, not an endpoint.

Let n be an odd square greater than one, L=lcm(1,...,n),
A=L F_n and G=(X^n-1)/(X-1). Define the monic integral pencil
D(T)=Res_X(G,A+T), W=D(0), J=D'(0), and C=gcd(W,J).
For every odd rational prime p, the union of the two corank-at-least-two
sets in #693 is **exactly** p|C, including primes dividing n.
Thus we can strip the entire collision-supported part from W by iterative
gcd with C, without factoring W or computing separate inverse contents.
If the remaining isolated part is not square, this proves nonsquareness
of the actual rational discriminant. The requisite uniform statement
about that part is not asserted.

## Proof, including the ramified zero fiber

Over a splitting field in characteristic p write n=a m with a=p^k
and p not dividing m. The primary factors of G are one identity block
of size a-1, and one block of size a at each nonidentity m-th root.
A linear factor with block size zero is omitted. Multiplication by A
is triangular on each block, with A(x) on every diagonal entry for its
root x. The order of zero of D modulo p therefore counts the sizes of
all blocks on which A vanishes at the root. When a=1, each block has size
one, so that order equals the corank of multiplication by A. Multiplying
by 1-X does not alter the corank.

When a>1, let e be the largest power of p at most n and b=floor(n/e).
In characteristic p the reduction of A is a nonzero multiple of
H_b(X)^e, with H_b=sum_{j=1}^b X^j/j, by taking precisely the terms
whose denominators have maximal p-adic valuation. Since e>=a, in
every block whose root is a zero of H_b, A is identically zero on
the whole block, not just nilpotent. On every other block A is a
unit. Therefore the equality between order of zero and corank still
holds. Explicitly set k=deg gcd(S_m,H_b), where S_m=(X^m-1)/(X-1), and
u=1 if H_b(1)=0, zero otherwise. The two coranks for A and
(1-X)A are
[
  r= a k+(a-1)u,qquad r'=r+(1-u)
  quad (a>1).
]
Multiplication by 1-X kills one dimension in the identity block if A
was a unit there, and changes no kernel size elsewhere. Since n is an
odd square and a>1, a>=9, so r is zero or at least eight; therefore
r>=2 iff r'>=2. The rational forms of #693 have these same coranks, by
their presentations as the perfect coefficient pairing composed with
the multiplications. The first two coefficients vanish modulo p
exactly when T^2 divides the reduced monic pencil, proving the claim.

Equivalently, at a degree prime the full characteristic pencil satisfies
[
 (T+A(1))D(T) =operatorname{Res}_X(X^m-1,A+T)^a pmod p.
]
At the actual strict-Q3 degree n=117²=13689 and p=3, a=81,
e=6561, and b=2. Here H_2=X-X² over F_3, so both coranks are
80. Therefore degree-prime collisions genuinely occur, and the
ramified formula cannot in general be replaced by band-1 exclusion.

This formula alone controls algebraic multiplicity, not kernel size.
The Frobenius saturation argument above is what makes it an exact
corank criterion; it is not generally valid for an arbitrary A.

## Avoiding a dense characteristic polynomial

For W≠0, write A^{-1}≡B/E in Q[X]/G with B integral and deg B<n-1.
Then J=(W/E)(n B(0)-B(1)). Indeed
J=W Tr(A^{-1}) by differentiation of the determinant; the sums of
j-th powers of the nonidentity n-th roots are n-1 for j=0 and -1
for 0<j<n-1. One can instead differentiate blockwise using Ramanujan
sums as trace weights. This is a coefficient formula at the actual
constant one, not an average over other members of the shift pencil.

For W positive the repeated exact divisions by gcd(W_current,C)
terminate, giving its full factor prime to C. A nonsquare remainder
has an isolated prime of odd valuation and hence proves the original
W nonsquare. The rational discriminant has the same squareclass since
n and L^(1-n) are squares and the odd-square discriminant sign is +.
The criterion is sufficient, not claimed necessary; odd valuations
at collision primes can also suffice. First remaining goal: find a
uniform obstruction to square remainder together with the simultaneous
Hasse collision equations for the actual constant-one coefficients.

Replay `python3 Yamamura/Research/check_ramified_collision_pencil.py`.
The modular checker compares full gcds, the exact characteristic
pencil at small degrees, and the independently deflated ramified gcd.
Lean supplies the saturation and threshold algebra, not the
resultant or trace-form linkage.
