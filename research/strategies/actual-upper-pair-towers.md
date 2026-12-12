# Actual opposite-label order-q² cancellation, on both angular sides

Refs #1, #539, #645, #660–#664 and #667. Mathematical research
with a separate rejected shortcut. Fixed target, graph, route,
workflows, verifier and toolchain are unchanged.

## Result, with the conductor distinction explicit

Set q=79 and p=37447=6q²+1. There are two infinite strict-Q3
families of **actual constant-one** degrees n=q^(2a). In both,
there are precisely two singular nonidentity roots at p;
they are of exact order q², have opposite labels in the
imaginary quadratic projection E=Q(sqrt(−q)), and both
have normalized valuation one. In one family the full
p-adic discriminant class is a square, in the other it is
not. The square-at-p family is nevertheless globally
nonsquare: 31 is an independent full local nonsquare-unit
witness for all its members.

This concerns the **order-q² conductor**, above the
order-q layer. It is not the primitive top conductor
q^(2a) for a>1, and it is not a claimed cancellation
counterexample at the prime square 79². Indeed at 79²,
#663 showed actual nonsquare unit at this same p; its
opposite upper pair needed a constant shift. This PR
gives the pair for the unshifted polynomial at genuine
strict-Q3 pure powers. It complements #664's actual
opposite **lower** pairs.

The marked prime satisfies (79/p)=−1 and p≡7 mod8,
compatible with the positive-sign real-quadratic content
mark at q≡7 mod24. This says only that the marked
prime itself is present in the quadratic content, not
that the actual full content has prescribed Jacobi signs.

## Exact digits without constructing the polynomial of degree n

For p^e≤n<p^(e+1), set b=floor(n/p^e),
c=floor(n/p^(e−1))−p b. Write H_d=Σ_(j=1)^d X^j/j.
At a split Teichmüller lift w, w^p=w mod p², and e≥2,
the actual normalized value is

    p^e F_n(w) ≡ H_b(w)
                 +p ( S_b(w) H_(p−1)(w)+w^b H_c(w) )   (mod p²),
    S_b(X)=1+X+...+X^(b−1).                               (1)

Indeed the only terms surviving modulo p² have indices
p^(e−1) i; those with i divisible by p make H_b.
The others decompose as i=p j+r, 1≤r<p, and have
p-adic coefficient p/r modulo p². Introduce b complete
blocks and a final block of length c, and use w^p=w.
The normalized constant has disappeared for e≥2.
The checker compares (1) against a literal evaluation of
the entire p^(e−1)-layer, independent of the block sum.

At p=37447, band 5, H_5 factors as (1/5) X D W with
D=(X−32850)(X−21813) and W irreducible quadratic.
The generator 729 has order q². These two roots are its
powers 1903 and 2055, with opposite quadratic characters
modulo q. The quadratic W cannot supply a q-power-torsion
root: its absolute residue degree is 2, whereas
ord_(q^j)(p)=1 for j≤2 and q^(j−2) for j>2 (the
q-adic valuation of p−1 is precisely 2). Thus for every
n=q^(2a) in band 5 with a≥1, the exact singular gcd
with S_n is D. In particular no omitted higher conductor
is silently assumed to be a unit; the complete leading
gcd proves that it is.

## Compression of the true regular angular factor

For these two roots x,y put R=Res(H_5,S_n/D), equally
Res(S_n/D,H_5) since n−3 is even. This gives the product
of the nonsingular normalized values modulo p: the actual
leading polynomial is H_5^(p^e), so the rational regular
factor is unchanged by Frobenius.

Evaluate S_n/D at 0, x, y and the two roots of W.
It is 1/(xy) at 0 and is
S_n'(x)/D'(x)=n/[x(x−1)(x−y)] at x, with the analogous
expression at y. Products of those factors differ from
−(x−1)(y−1) by a square. The leading factor (1/5)^(n−3)
is a square as well. Thus the **exact angular squareclass**
of R is

    [−(x−1)(y−1) · N_Fp²/Fp( (β^n−1)/((β−1)D(β)) )],

where β is a root of the monic form of W. In particular
the regular **character** requires only n modulo p²−1,
not an additional period modulo p for the scalar n².
The checker compares this with the uncompressed resultant.
At normalized depths (1,1) the full local sign is the
character of the regular factor times the two divided
digits. The overall normalization and degree multiplier
are squares since n is an odd square.

## Seeds, recurrence, and a second explicit large exponent

Exact constant-one anchors:

| a | floor(log₂ n) | (e,b,c) at 37447 | two divided digits | regular residue | full unit |
|---|---:|---|---|---:|---|
| 146 | 1840 | (121,5,10948) | (33905,26837) | 687 | 14343, nonsquare |
| 528 | 6656 | (438,5,17393) | (7391,6937) | 26415 | 17603=14255² mod p |

At a=528, the leading band at 31 is 9 and the actual
normalized word is 21, a nonsquare. All nonzero factors
of H_9 over F_31 are squarefree, avoid X=1, and have
degrees 1,1,3,4. Their periods divide
L=917055360=lcm(31−1,31³−1,31⁴−1).
The ordinary finite-field resultant, with the identity
root excluded, verifies this witness independently of p.

For the square-at-p seed a0=528, preserve the first
two base-p digits, the leading base-31 digit, and
the Q3 position. Fix also a≡a0 mod 9900. In fact
9900 is the order of q² modulo
M=lcm((p²−1)/q²,L)=4292736140160, coprime to q.
Because n is divisible by q², this preserves n mod
p²−1 and n mod L. Thus the angular compression above
and the rescue at 31 are both preserved. The same
period is sufficient for the nonsquare-at-p seed
a0=146 (no rescue needs to be retained for it).

Each digit/quarter condition is an open interval on a
fractional part of 2a log(q)/log(r), for r=p,31,2,
containing its seed. None of the seed positions lies
at a boundary. Along a=a0+9900j, simultaneous recurrent
returns arbitrarily close to zero for the vector
(19800 log(q)/log(r))_r modulo 1 give infinitely many
members of each family. To see this without any
logarithmic independence assumption, partition the
three-torus into small boxes and subtract two of the
first N multiples in the same box. The resulting
positive return times are unbounded as the boxes
shrink, unless some fixed positive return is exact,
in which case its multiples suffice.

In fact the return sets can be taken with bounded gaps in
j, hence positive lower density among the exponents in
the indicated progression. In the compact subgroup
generated by the rotation vector, nonnegative multiples
are dense (recurrence approximates each negative
multiple). Translates of the return neighborhood by
negative nonnegative-multiple times form an open cover
of this subgroup. A finite subcover ensures that from
any orbit point one of a bounded set of future steps
lands in the neighborhood. This does not assert
independence of the three logarithmic ratios or give
a useful bound on the gap length.


The checker also certifies the explicit second square-at-p
exponent a=5620138369233828, congruent to 528 modulo 9900,
with base-p exponent 4663876814502559, base-31 exponent
14302267344469063, and dyadic index 70856240108135326.
It verifies the strict band/quarter inequalities by
rational interval bounds for logarithms, without
constructing an integer of 70 quadrillion bits. The
integer modulus checks and unchanged digits certify the
same marked square class at p and full nonsquare unit at 31.
The large exponent was located numerically; only the
independent rational interval proof is used as a certificate.

## Reproduction and first gap

    python3 Yamamura/Research/check_actual_upper_pair_towers.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean checks the Teichmüller block algebra, the two-root
regular square factor, the period algebra, and numerical
word identities. The factorization, exact local evaluation,
logarithmic interval bounds and recurrence are separate
reproducible proofs, not a Lean final endpoint.

Remaining: at arbitrary prescribed prime squares, determine
whether any actual primitive top-conductor opposite pairing
is possible, and in either case force a surviving odd
valuation or nonsquare unit. An order-q² collision in a
pure tower cannot settle that question.
