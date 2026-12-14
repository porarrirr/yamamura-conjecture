# A genuine even correction kills every integral scalar-free contrast mod 24·257

A separate control for #871, extending the four odd/odd edges of
[#908](yam-871-cycle257.md). It tests the specific proposed
strengthening from quadratic characters to **all multiplicative
contrasts whose scalar exponents cancel exactly**. It does not
refute a theorem restricted to OddSquare.Residual, nor does it
make the discriminant a square. This is an exact computation with
a paper recurrence argument, not a Lean proof.

## Statement

There are infinitely many exponents e with n=9·257^(2e) strictly
in Q3 such that, for W_d=Res(Phi_d,L_n F_n), d>1 dividing n:

1. At 19,1543,13879,23131 the whole product W has precisely the
   four shared-odd edges below, and at 3583 it has just one
   order-9 contact of depth 2. The product is locally square at
   each of these five primes.
2. Remove their **complete** valuations from each W_d, writing
   W'_d for the remaining integer. There is one unit z mod 24·257
   with W'_d=z^phi(d) mod 24·257 simultaneously for all d.
   Hence product (W'_d)^c_d=1 mod 24·257 for every integral
   vector with sum c_d phi(d)=0, allowing negative exponents.
3. At 47 the full product remains a nonsquare unit by Band 2.

Thus the repeated depth allowed by the [order test](contrast-uniform.md)
is a real arithmetic phenomenon even together with the four
edges. We do **not** assert that 19 is the only shared primitive
prime, or that there is no other odd support. The construction
does not test every local character, higher powers of 257, all
primes, or weights with a different scalar condition.

## Actual prefixes and critical values

Take e=6836944137150080082997. The table notation is that of
#908: m p^(k-t) < n < (m+1) p^(k-t). The contacts and regular
products use p^k F_n, with k=floor(log_p n), and the full unit
means the first nonzero residue after removing the whole depth.
Multiplication by the unit (L_n/p^k)^phi(d) on each packet
does not change the local squareclass.

| p | k | t | m | roots | orders | depth/unit | regular | full |
|---:|---:|---:|---:|---|---|---|---:|---:|
|2|109468015651671675592371|2|6| | | | | |
|3|69066628139065655987266|0|1| | | | | |
|19|25769746612962175989966|3|34742|7,17|3,9|(3,16),(1,3)|12|6|
|47|19707672084246046111109|0|2| | | | | |
|1543|10335437349770085691187|1|234196|681,728|3,771|(1,1400),(1,1530)|690|477|
|3583|9271487900405609018028|2|559667490|1988|9|(2,1699)|2206|176|
|13879|7955168258932807046576|1|196527|871,11949|9,2313|(1,12747),(1,4545)|10024|387|
|23131|7550799343855554893417|1|48005509|9552,22106|771,2313|(1,6037),(1,20970)|12595|5805|

The checker imports the #908 rational log bounds and its
two-contact arithmetic, overriding the exponent. Every prime is
checked by trial division. The binary cell gives the strict Q3
inequalities and the ternary cell a monomial reduction. At 47
the cell is Band 2, n=25 mod 46, and 3(1+2^n)=15 mod 47 with
15^23=46 mod 47. Thus this is a deliberately **nonresidual**
control for the whole discriminant.

## The fifth site, including every extension-field branch

Write p=3583, r=1988, b=43 and G_n=(X^n-1)/(X-1). We have
p not dividing n, r of order 9, and b H_b=X(X-r)h over F_p
with h monic of degree 41, h(1)h(r) nonzero. Its checked
factorization has degrees 1,1,1,1,1,4,13,19. For each factor
f the checker proves X^(p^deg(f)-1)=1 mod f and checks that
gcd(f,X^n-1)=1 using n reduced modulo this period. The factors
multiply to h. This proves that r is the **only** contact on
the full stationary set, without an assumption that all
contacts split.

For T=G_n/(X-r), deg T=n-2 is odd. Frobenius preserves the
regular product. Interchanging the two resultant arguments
gives the regular product

    Res(T,H_b)=(-1)^b b^(2-n) T(0) T(r) Res(h,T),
    T(0)=-1/r,       T(r)=n/(r(r-1)).

Compute T modulo each f by dividing X^n-1 by (X-1)(X-r)
and verify the identity before taking the resultant. This
gives 2206. With w the Teichmueller lift of r and m=559667490,
the top three digits give

    p^k F_n(w) = sum_{j=0}^2 p^j
        sum_{i<=floor(m/p^(2-j)), p not dividing i} w^i/i
      = 1699 p^2 mod p^3.

This is the actual harmonic value, not a leading-digit zero
test. The constant vanishes at this precision. As in #908,
in row j complete blocks of length p^(3-j)(p-1) vanish by
summing a geometric progression over translates by p^(3-j).
In the last row shorter blocks of length p have ratio r.
Multiplication by the regular product yields 176 mod 3583,
a nonzero square. This verifies depth 2 with no second contact.

## Why one scalar fits every packet

In index order 3,9,771,2313 the removed integers are

    19^3·1543, 19·13879·3583^2, 1543·23131, 13879·23131.

All are 5 mod 8 and 1 mod 3. By the dyadic determinant
calculation of #96 specialized in #908, precisely these four
packets are 5 mod 8, all others 1. All original packets are
1 mod 3 by the monomial leading digit and even phi(d).
Consequently every W'_d is 1 mod 24.

At q=257 put c=L_n/(q^(2e)·2520), a q-unit. The leading
polynomial gives W_3/c^2=148 and W_9/c^6=45 mod q. At every
q-bearing index d=j q^i, j=1,3,9 and i>=1, Phi_d reduces
to Phi_j^phi(q^i), and the latter exponent is a multiple
of 256. The three relevant base values 190,148,45 are
nonzero, so all those W_d are 1 mod q. The removed integers
at 771 and 2313 are also 1 mod q.

After stripping just the four old edges, the ratio W_3^3/W_9
changes from 17 to 8, of order 16. A prime of order at least
32 could pay for this at even depth. Here 3583 has order
exactly 32 and 3583^(-2)=8 mod 257. Stripping this fifth
place, which lies in the denominator packet, makes the ratio
1. More precisely,

    W'_3/c^2 = 11 = 36^2,    W'_9/c^6 = 46 = 36^6 mod 257.

Take z=1 mod 24, z=36c mod 257 by CRT. This proves the
simultaneous scalar statement for all 6e+2 packets. In
particular all stripped packets are unit squares locally at
2,3,257. The product of the removed powers is a square, so
the full product is also locally square at these three primes.

## Recurrence, replay and scope

As in #908 only finitely many fixed integer moduli M are
needed for exponent reductions. Write M=257^a u, gcd(u,257)=1.
Here a<=log_257(23131^2075)<2e, so the 257-part stays zero.
On a single progression through e (take a common multiple of
all phi(u) for the step) all other residues are unchanged.
Simultaneous returns of the translation by the corresponding
vector of logarithm increments on a finite torus occur
arbitrarily close to the starting phases infinitely often.
All displayed windows are strict. No independence hypothesis
on logarithms is used. This preserves the five computations,
the two small leading digits and the Band-2 witness at 47;
the additional higher indices are covered uniformly above.

From this directory with Python 3.12.16, python-flint 0.9.0
(FLINT 3.6.0), assertions enabled, and the sibling checker
yam-871-cycle257.py of #908 present:

    python3 -m pip install python-flint==0.9.0
    python3 -B contrast-five.py

Observed one-process replay: 16.33 s wall, at most 27,292 KiB
peak child RSS under a Python launcher. No massive integer n
is constructed. The separate all-band C++ scan is **not**
needed to reproduce this example.

What remains is a genuinely surviving full-product parity
witness at *each prescribed residual composite root*. Neither
the existence of one even correction nor blindness of these
scalar-free tests decides that question.
