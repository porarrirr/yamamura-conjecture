# Prime-to-p semisimple transport of harmonic squareclasses

Refs #1 (scope comment 7569699233), #480/#488/#497/#498.
This refines #497's transport modulus for the actual unshifted
harmonic input. It does not force a witness for each degree.

Fix p odd and J>=2. Use the hypotheses and top denominator
prefix M of #497: n is an odd square prime to p, e=floor(log_p n)
is at least J, m=floor(M/p^(J-1))>=2, and K=m H_m/X is
monic in F_p[X]. Assume the active stationary depths are <J.
Define

    L0 = ord(X in (F_p[X]/rad(K))^*).

Then the complete local discriminant squareclass depends only
on M and n mod L0, among those odd squares. In particular no
p-power and no separate p-1 factor in the transport modulus
are needed. The exact unit residue need not stay the same;
the renormalized exact unit below does. L0 divides the lcm
of p^j-1 for j up to the degree of K, and can be found
without factoring K. This is a sufficient modulus and
not a claim that the sign has no shorter period.

## Proof: leading stationary digits and regular quotient

Put S=gcd(G_n,K), and Q=G_n/S over F_p. Because p does not
divide n, G_n is separable. K has nonzero constant coefficient,
and a geometric root rho of K belongs to S exactly if rho!=1
and rho^n=1. Thus S is determined by n mod L0. The normalized
stationary values modulo p^J at its Teichmuller lifts depend
only on M and those lifts, by the exact coefficient slicing
of #497. Hence their depths and unit residues under the
stated bound do not require any further congruence.

For the complement, evaluate Q at roots rho of K as follows:

* If rho=1, Q(1)=n/S(1). The identity is never in S.
* If rho!=1 but rho is a root of S, Q(rho)=G_n'(rho)/S'(rho)
  = n/[rho(rho-1)S'(rho)].
* Otherwise Q(rho)=(rho^n-1)/[(rho-1)S(rho)].

Thus each value is determined by n mod L0 after removing
one factor of n at each root of S or at rho=1. This applies
even if K has repeated roots: include each evaluation
with its multiplicity in K, not only once. Let a count
the total multiplicity of those special roots; it can be
computed as deg gcd(K,(S(X)(X-1))^(deg K)).
Then n^(-a) Res(K,Q) is invariant under the reduced modulus.

Restoring the monomial X and swapping the resultant arguments
contribute factors determined by S and n parity. Restoring
the scalar leading coefficient contributes m^(-(n-1-deg S)).
If U is the exact p-free normalized resultant unit, the
quantity

    U * m^(n-1-deg S) * n^(-a) mod p

is consequently invariant at fixed M and n mod L0.
Since n is a square and n-1 is even, the Legendre symbol
of the removed factors is constant across the compared n
(the m exponent has fixed parity deg S). The normalized
resultant has the actual discriminant squareclass for
odd squares, so both local bits are transported.

## Exact replay and boundaries

`node Yamamura/Research/check_semisimple_squareclass_transport.js`
compares the full #497 residue with the derivative-normalized
representative n'=1 mod p, n'=n mod L0 at every template and
its higher Q3 counterpart. All eight counterpart degrees
change n mod p; at p=43 the degree also changes mod p-1
(from 37 to 9). Four controls change the exact unit residue
but preserve its sign and the renormalized unit.

The checked moduli include 885780 rather than 9743580 at
p=11, band 9; 549 rather than 28548 at p=13, band 4; and
441 rather than 778806 at p=883, band 2. There is a
rho=1 control at (n,p)=(441,11), and repeated K controls
at (1681,7) and (6889,13). No assumption of squarefree K
is made. This does not apply when p divides n or a retained
depth reaches J. Lean, Mathlib cache, project tests and
Lean 4.36.0 compiles `Yamamura.Research.SemisimpleSquareclassTransport` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.SemisimpleSquareclassTransport` and `Yamamura.Target`; import/axiom audit clean).
an active root and the norm product with multiplicity.

## Lean verification status

`Yamamura.Research.SemisimpleSquareclassTransport` compiles under Lean 4.36 and is kernel-checked: the square-factor transfer iff — multiplying by the square scalar `n` does not change the squareclass — modulus sharpening `778806 = 441·1766` with `441 = 21²`, and repeated-multiplicity parity. Registered as graph node `semisimple-squareclass-transport-input`. Pointwise compatible prime/prefix selection remains unformalized.
