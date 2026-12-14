# A scalar-free order test and an all-band composite-root obstruction

For #871, extending the q-free sign filter of #260/#895 and the
four-place control of #908. **Paper argument + finite computation;
not Lean-verified.** The main implication below holds for every
exponent, not merely the exponents in the phase example. Its last
alternatives are *necessary conditions*, not an odd-support theorem.
See [the independent five-place control](contrast-five.md) for why
a higher-order test can still be paid for by an even depth.

## Uniform test at one degree prime

Let n=h q^(2a) be an odd square, q an odd prime, a>=1, h>1,
q not dividing h. Write L=lcm(1,...,n), H_t=sum_{j=1}^t X^j/j,
F_n=1+H_n, W_d=Res(Phi_d,L F_n) and W the product over d>1
dividing n. The W_d are odd (mod 2 the polynomial is a monomial
with unit coefficient) and positive by pairing nonreal conjugate
roots. In particular no sign is lost when factoring them. W has
the rational discriminant squareclass: Disc(F_n)=n L^(1-n) W
in these degrees, as in #908.

Call the d>1 dividing h tame indices here. Put l=floor(log_q h),
b=floor(h/q^l) and C_d=Res(Phi_d,H_b) mod q for these indices.
Assume **all these C_d are nonzero**. Choose odd integers c_d
with sum c_d phi(d)=0. Such a choice always exists: let g be the
gcd of the phi(d). The minimum 2-adic valuation occurs only at
prime powers, since phi is multiplicative and all primes are odd.
For each prime attaining the minimum, its exponent in the square h
is even; hence an even number of quotients phi(d)/g are odd.
So 2g divides h-1=sum phi(d). Solve sum z_d phi(d)=(h-1)/2
by Bezout and take c_d=1-2z_d.

Set D_p=sum c_d v_p(W_d), k_p=v_2(ord_q(p)) for p!=q.
For any finite set S of primes other than q define the residue

    R_S = (product C_d^c_d) / (product_{p in S} p^D_p) mod q.

Signed powers here are in the unit group of F_q. Suppose
v_2(ord_q(R_S))=s>0. Then **outside S and q** one of the following
holds:

* a prime p with k_p>0 has v_p(W) odd;
* a prime p with k_p>=s+1 has positive even total tame depth,
  D_p nonzero and 1<=v_2(abs(D_p))<=k_p-s.

In particular s=v_2(q-1) forces the first alternative.

Indeed L F_n reduces modulo q to
(L/q^(2a+l)) H_b(X^(q^(2a+l))). Frobenius permutes primitive
d-th roots, so W_d is C_d times the unknown unit scalar to the
power phi(d). This cancels exactly in the signed product.
Thus R_S is the product of p^D_p over p outside S and q.
At every q-bearing index, v_p(W_d) is a multiple of ord_q(p):
the norm factors through Q(zeta_q), where every prime above p
has residue degree ord_q(p). This holds even when p divides the
other part of the index. For k_p>0, the parities of v_p(W), the
total tame depth and D_p therefore agree. The order of a product
divides the lcm of its factor orders; some factor p^D_p must
supply at least s powers of 2. Its 2-part has exponent
max(0,k_p-v_2(abs(D_p))). This proves the alternatives, including
when individual exponents are negative. If h=1 there are no tame
indices and **this test is silent**.

## Specialization: a quantified alternative for every e>=1

Let n=9·257^(2e), U=W_3, V=W_9, a_p=v_p(U), b_p=v_p(V).
Here and below "primitive" for a rational prime p means
ord_257(p)=256. At least one of the following must occur:

1. A prime p with ord_257(p)>1 has odd valuation in W.
2. There is a primitive prime p>1,000,000 with a_p,b_p both odd.
3. The only primitive prime with a_p,b_p both odd is 19, with
   the indicated profile in the table. There is another prime
   r!=19,257 with **positive even** a_r+b_r and
   ord_257(r)>=2^(s+1), where s is as below.

| (a_19,b_19) | s | least possible order forced at r |
|---|---:|---:|
| (3,1) | 4 | 32 |
| (1,1) | 7 | 256 |
| (1,3) | 5 | 64 |
| (1,5) | 7 | 256 |
| (1,7) | 6 | 128 |
| (1,9) | 7 | 256 |
| (1,11) | 3 | 16 |

In the s=7 rows, v_r(W)=2 mod 4. No assertion here bounds
r from below by the scan cutoff. This result does not require
Q3 or a failed Band-2 search, so it also applies on their
intersection; it does not show the last two alternatives there
are impossible.

**Proof.** For any prime q>9 in n=9 q^(2e) we can use the integer
polynomial 2520 H_9 and scalar c=L/(q^(2e)·2520). Its resultants
against Phi_3 and Phi_9 are

    A=3109591, B=98481394090065580021, 2520 H_9(1)=7129.

Thus U/c^2=A, V/c^6=B mod q. At q=257, A,B reduce to 148,45,
both of order 256. Since U is positive, some primitive p has a_p
odd: these are exactly the nonsquares mod 257. If 1 fails, all
such primes have b_p odd too, by the norm argument. In general,
for q not dividing AB, opposite quadratic signs of A and B would
already imply a prime with even order and odd full valuation.
Here the signs match instead.

Neither 2 nor 3 can supply the required odd tame valuation. For
3, direct rational summation for 1<=t<=68 gives positive
v_3(H_t(1)) precisely at 2,7,22. No further positive node exists:
H_{3u+j}(1)-H_u(1)/3 is 3-integral for 0<=j<3, so a positive
node with u>=1 needs a positive parent. In particular if n>=69
then v_3(H_n(1))<=-1. For any primitive third or ninth root zeta,
F_n(zeta)-F_n(1) has valuation >-1 (v_3(3)=1), since 9|j terms
vanish, other denominators have valuation at most 1, and zeta
reduces to 1. Consequently a_3=2t,b_3=6t where
t=v_3(L)+v_3(F_n(1)), both even. For p!=3 with p=2 mod 3,
both depths are even by factoring through Q(zeta_3). It remains
to consider p=1 mod 3.

If e>=2 then n>10^6. At every prime p<=10^6 with p=1 mod 3
the polynomial L F_n reduces to a nonzero scalar times a
Frobenius power of H_j, for j=floor(n/p^floor(log_p n)).
The all-band scan below leaves only 19 and 548461 for a contact
at **both** 3 and 9; the latter has order 64 mod 257. Therefore,
if 1 and 2 fail, the only primitive shared odd prime is 19.
For e=1, n=594441, p=1459 has order 256 mod 257, j=407.
The only root of H_407 among nontrivial ninth roots is 366, of
order 9. With its Teichmueller lift w one has
p F_n(w)=114p mod p^2 by a direct sum **including the constant p**.
This gives (a_p,b_p)=(0,1), hence 1 holds.

The prefix proof below gives exactly the listed *upper set* of
possible odd profiles at 19 (not a realization claim). Use
(c_3,c_9)=(3,-1), so D_p=3a_p-b_p. The original ratio A^3/B
is 17=19^216 mod 257, of order 32. Removing S={19} gives
R_S=17·19^(b_19-3a_19), of order 2^s as tabulated. The uniform
test proves 3 in the absence of 1 and 2. For s=7 it forces
v_2(abs(D_r))=1; since D_r=4a_r-(a_r+b_r) and the other depths
are multiples of 256, v_r(W)=2 mod 4.

## Exhausting all leading digits, not sampling a tower

Exact search question: for p<=1,000,000 prime, p=1 mod 3,
1<=j<p, does H_j meet both Phi_3 and Phi_9 over the algebraic
closure? For each primitive cube root z in F_p the recurrence

    A_j=j! z^(-j) H_j(z)=j z^(-1) A_(j-1)+(j-1)!

detects the cubic hits. At each hit, accumulate the nine residue
sums t_i=sum_{1<=a<=j,a=i mod 9} 1/a using separate numerators
and denominators. For X^3=z, write H_j=u+vX+wX^2 with
u=t_0+z t_3+z^2 t_6, and similarly for v,w. A primitive ninth
root over this z is a zero exactly when
u^3+z v^3+z^2 w^3-3zuvw=0; this norm also handles nonsplit
orbits. Test **both** z, regardless of which gave the cubic hit.

The C++ arithmetic uses unsigned 64-bit values below 2^64:
the largest recurrence input is below 10^18+10^6, and the
subtraction in the norm is padded by 3p. For odd p the reciprocal
floor((2^64-1)/p) equals floor(2^64/p); using the high half of a
128-bit product underestimates the exact quotient by at most one.

The exhaustive output (counts: primes, digits, cubic hits, joint
hits) is:

    pair 19 5
    pair 19 10
    pair 548461 245357
    counts 39231 18788561574 78108 3

At 548461 the roots 71813 and 135004 have orders 3 and 9;
the separate Python script rechecks these by ordinary modular
inversion. This is a **leading-polynomial candidate**, not an
assertion that the tower attains this band or has odd depths at
that prime. The sweep does not constrain p>10^6.

## All possible 19-prefix lengths

For joint hits the digit j=5 has exactly the roots 7 and 17
of orders 3 and 9 among nontrivial ninth roots. Digit 10 has
exactly 11 and 9 respectively. These roots lift separately
since 19 does not divide n. Let p=19, w^p=w the lift of the
specified root, k=floor(log_p n). For 1<=h<=k the h-digit
prefix m=floor(n/p^(k-h+1)) satisfies

    p^k F_n(w) = B_h(m) mod p^h,   B_h(m)=p^(h-1) H_m(w).

Indeed terms of denominator valuation below k-h+1 vanish, and
the constant vanishes. From a live node (m,B_h(m)=0 mod p^h)
the child for digit j has value

    B_(h+1)(pm+j)=B_h(m)+p^h sum_{1<=i<=pm+j,p not dividing i} w^i/i.

The checker stores B at absolute precision p^12 and uses
1/(pt+r)=sum_{i=0}^{11-h}(-pt)^i/r^(i+1) mod p^(12-h).
For the full blocks let S_i=sum_{0<=t<m} t^i w^t. Telescoping
gives (1-w)S_i=[i=0]-m^i w^m+w sum_{u<i} binom(i,u) S_u.
The incomplete block is added term by term. The nonempty
frontier sizes from h=1, followed implicitly by extinction, are

    digit 5, root 7:    1 1 2
    digit 5, root 17:   1 1
    digit 10, root 11:  1
    digit 10, root 9:   1 3 5 3 1 1 3 2 2 3 1

There is also a finite-length check: if k=h and the node is
still live, the constant would enter at the next precision. At
every live node the checker tests every possible last digit j;
none makes pm+j an odd square divisible by 9 and prime to 19.
Thus there is no omitted terminal exception. Depths are bounded
by (3,2) at digit 5 and (1,11) at digit 10 for the tower,
giving the claimed possibilities when both depths are odd.

## Replay and remaining obligation

From this directory, with Python 3.12.16 (standard library,
assertions enabled), g++ 14.2.0 on Linux:

    python3 -B contrast-uniform.py
    g++ -std=c++17 -O3 -Wall -Wextra -Werror contrast-bands.cpp -o /tmp/yam-871-contrast-bands
    timeout 30 /tmp/yam-871-contrast-bands 100000
    timeout 480 /tmp/yam-871-contrast-bands 1000000

The Python replay took 0.932 s and at most 20,460 KiB peak child
RSS as measured by a Python launcher. The one-thread C++ pilot
gave counts 4784 227274132 9668 2 in 2.08 s, at most 8,448 KiB
including the launcher overhead. The full run took 189.30 s
wall / 188.35 s user with a sieve of 1,000,001 bits plus fixed
working space. A second full run gave identical output in 204.62 s
wall / 201.85 s user, at most 8,448 KiB measured child peak RSS
including timeout/launcher overhead. Raise the timeout on slower
hosts. Assertions must remain enabled.

For #871 the next *mathematical* goal is to exclude simultaneous
shared primitive odd support and the required even corrections,
or force independent odd full support on residual inputs. The
five-place example shows why a single even correction cannot
simply be dismissed. No target, proof graph, or Lean link is
changed here.
