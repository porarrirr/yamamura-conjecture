# The four exact collision jets have one dyadic residue in strict Q3

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7650515279), following #693, #699, #766, #774. Fix an odd square n in strict Q3 and let M=2^k be its largest dyadic power from below. Assume M≥1024. Write A=L_n F_n, W=Res(G,A), and J_e=W Tr(z^e/A), the exact integer weighted norm jets. Then
```
J_2 = J_3 = J_4 = J_5 = −W/A(1)      modulo 256.
```
The quotient in this formula is a residue, as A(1) is odd. Consequently the old Gram leading minors satisfy
```
D_(m−1)(U) is odd,
256 | D_(m−1)(V),
256 | D_(m−2)(U),
65536 | D_(m−2)(V),                    m=n−1.
```
In particular the same four jets that recover both tame corank-two products acquire a genuine quartile-dependent joint constraint. This does **not** imply that two odd-prime Jacobi products disagree.

## Proof by a valuation-weighted envelope
Work in the integral cyclic algebra modulo 256. Write M F_n = X^M b, and L_n/M=c odd. The normalized b is congruent to 1 modulo 2: only the exponent M has denominator 2-adic depth k. Discard each coefficient of b−1 with valuation at least 8. Every remaining term has valuation delta between 1 and 7, an exponent i−M divisible by 8 (i is a multiple of M/2^delta), and
```
|i−M| ≤ delta M/2.
```
For delta=1 the only possible exponents come from i=M/2 and i=3M/2. For delta≥2, 1≤i≤n<7M/4 gives |i−M|≤M≤delta M/2. The original constant contributes valuation k≥10 and has already disappeared.

The finite geometric expansion in −(b−1) represents b^(−1) modulo 256. In each surviving product the valuations sum to at most 7; hence its Laurent shift s is divisible by 8, with |s|≤7M/2. A term of X^e A^(−1) could contribute to the constant cyclic coefficient only if e−M+s=j n. Since 3M<2n, 2≤e≤5 and M≥1024, the envelope gives −2≤j≤1. Modulo 8 this would require e≡j because n≡1 mod8. None of 2,3,4,5 matches those four residues. Thus the cyclic constant coefficient vanishes.

The trace on the nonidentity roots is n times the cyclic constant coefficient minus evaluation at 1. Therefore Tr(z^e/A)=−1/A(1) modulo 256 for e=2,3,4,5. Multiplying by W proves the jet congruences. Modulo 2 the integral A remains a unit monomial at all nth roots, so W is odd. Insert the four congruences into the exact inverse-moment formulas of #774; all divisors n,W are odd and each V difference contributes a factor of 256. This proves the displayed Gram divisibilities.

## Ninth digit: one possible actual exceptional equation

For M≥2048 keep terms modulo 512. Now surviving shifts
have |s|≤4M and remain divisible by 8. The only new possible
values of j are 2 and −3, at e=2 and e=5 respectively.
For j=2 the condition s=2n−2+M is within two units of 4M
and forces s=4M, hence n=3M/2+1. This term uses eight
positive exponent delta=1 factors. For j=−3 the shift
s=M−5−3n is strictly below −7M/2. The only possibilities are
−4M (eight negative delta=1 factors), or −15M/4 (six
negative delta=1 factors and one factor at i=M/4,
delta=2). To see this, a factor with delta≥3 loses more than
M/2 from its envelope; two delta=2 factors lose at least
M/2; a positive delta=1 instead of a negative one loses M.
The second shift has seven placements of its delta=2 factor.
All these exceptional coefficients are 256 modulo 512,
including the odd expansion/placement sign. Thus the common
jet value −W/A(1) persists modulo 512 except for an added
256 in J_2 when n=3M/2+1, and in J_5 when 3n+5 is 5M or
19M/4. The result here holds already for n≡1 mod8 without
assuming it is a square.

For odd-square n=s² with M≥2048, the first two equations
are impossible. For the first, (s−1)(s+1)=3M/2 and the
two halves are consecutive coprime integers with product
3·2^(k−3). Their odd member is 1 or 3, so a large k is
impossible. For 3s²+5=5M, put s=5t and get 15t²+1=2^k.
Modulo 3, k is even. The odd coprime factors 2^(k/2)±1
have product 15t². Modulo 8 the minus factor must have
squarefree part 15 (the only divisor with residue 7),
so the plus factor is a square. A square one larger than
a large power of two is impossible since its root minus
and plus 1 are even powers of two differing by 2.
The possible remaining exceptional equation is
3s²+5=19·2^(k−2); no claim of exclusion is made.

## Checks and next step
Run `python3 Yamamura/Research/check_dyadic_four_weighted_jets.py` and `python3 scripts/verify.py`. The sparse cyclic checker computes the inverse independently of the trace proof on actual degrees, including degrees specified via roots in dyadic quartiles for k up to 250; it checks multiplication by the inverse as well as all four traces. For small k it independently enumerates every original denominator. Lean checks the support-envelope and residue exclusion inequalities; the weighted Laurent and Gram bridges are written. The next step is to link the dyadic vanishing of the same four jets to their **odd** support saturations and Jacobi numerators; no such link is asserted here.
