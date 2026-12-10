# Pure wild norm at every level, and square-cofactor harmonic trees

Refs #1 ([scope 7573222561](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7573222561)), #58/#481/#505/#506/#510. Mathematical research, exploration. Resolves the identity-depth branch of #505 for the prime set below; it does not control the nonidentity tame contribution or choose a witness for every Q3 degree.

## Exact pure-wild squareclass at every level

Let p be odd, n=Np^a with p not dividing N and a>=1,
and write
```
 u = v_p(p^a F_n(1)).
```
For b=1,...,a the actual pure conductor factor R_(p^b)
has local class [p] if u>=2(a-b)+2, and is a square otherwise.
All normalized unit bits are square. In particular the pure
product contributes the class
```
 [p^min(a,max(0,floor(u/2)))].
```
This formula uses no tame hypotheses or band condition.

### Proof

Use #58's binomial Taylor expansion
```
 F_n(1+X)=F_n(1)+sum_(j=1..n) binom(n,j) X^j/j.
```
At a primitive p^b-th root xi put pi=xi-1; its valuation
is 1/(p^(b-1)(p-1)). For r=v_p(j),
v_p(binom(n,j))>=max(0,a-r), by the n/j expression.
Thus the j-term is bounded below by
```
 max(0,a-r)-r + p^(r-b+1)/(p-1).
```
The bound has a unique minimum as a function of the
integer r at r=b: below b its consecutive differences
are -2+p^(r-b+1)<0, and above b they are positive
(including the regime past r=a). At r=b the bound is
attained only at the smallest j=p^b. At that j,
binom(n-1,p^b-1)=prod_(k<p^b,k>=1)(n-k)/k is a p-unit,
so equality in the whole bound does hold. The variation
therefore has valuation a-2b+1+1/(p-1), and its quotient
by binom(n,p^b)*pi^(p^b)/p^b is a principal unit.

Now F_n(1) has integral valuation u-a, so the two
leading terms cannot tie. If the rational constant
dominates, the norm of the comparison constant is an
even power and the norm of the quotient is principal.
If the variation dominates, the rational coefficient
again has even norm exponent; N(pi)=p and p^b is odd.
The norm of the principal unit has residue 1, hence
is a square. Scaling by L_n to get R_(p^b) only
introduces another even norm exponent. Counting the
levels that meet the threshold proves the formula.
The Taylor minimum is credited to #58; here the
all-level class and exact angular bit are recorded.

### Unscaled cofactor threshold

For any m, the complete unit-denominator sum
U_p(pm)=sum_(1<=k<=pm,p not dividing k) 1/k vanishes
mod p, by summing reciprocals in each full residue
block. Iterating H_(pm)=H_m/p+U_p(pm) gives
```
 p^a H_(Np^a) = H_N mod p².
```
Thus for a>=2 the *top* pure-wild norm has class [p]
if and only if v_p(H_N)>=2. If v_p(H_N)<=1 then
u=v_p(H_N)<=1 and **every** pure-wild factor is square
individually, regardless of leading band or the
nonidentity tame valuations. This applies to all even
ramification exponents occurring at odd square degrees.

An actual all-level cancellation control is n=847=7*11²:
u=4; both pure conductors 11 and 121 have class [11],
so their product is square. Direct reduction and change
of basis X=1+pi gives exact normalized norm valuations
31 and 121. This is not a square-degree example. Five
controls, including n=121, were folded independently
in their cyclotomic quotients at every pure level.

## Exact harmonic trees on odd-square indices

As in [Boyd's study](https://doi.org/10.1080/10586458.1994.10504298)
and [Carofiglio, Cherubini and Gambini](https://doi.org/10.1017/S0004972725100154),
let J_p be the set of positive harmonic valuations. If a
parent has valuation <=0 then every child pm+r has valuation
v_p(H_m)-1, because its unit-denominator contribution is
integral. Start with 1,...,p-1; only positive nodes need
children. To qualify a cutoff, the frontier must actually
become empty while enough precision remains for each node;
no truncation of a nonempty high-digit frontier is counted
as a certificate.

Use modulus p^t to evaluate a full block sum U_p(p m).
Expanding (pi+j)^(-1) through t-1 gives an integer-valued
polynomial in m of degree at most t, modulo p^t. Its low
values at m=0,...,t can be computed by direct modular sums.
Newton's formula evaluates it at arbitrary m as
```
 U_p(p m) = sum_(j=0..t) binom(m,j) (Delta^j U)(0) mod p^t.
```
The binomial basis is important: its coefficients can be
used modulo p^t even when factorials are not invertible.
The implementation strips p-powers before each division in
the binomial recurrence, retaining integral units and exact
valuations. It independently compares a power-sum evaluator
using sum binom(i,j)=binom(m,j+1). The small-digit identity
H_(pm+r)=H_m/p+H_r mod p determines which children could
survive before computing their higher digits.

Results: the complete trees for all 217 odd primes p<=1379 other
than p=397,1277 include 88,260 positive nodes. The 39,175,456
checked cells include rejected children (many by the exact
low-digit test). The **only positive odd-square cases** are
(p,N)=(109,25),(227,5041),(439,225),(1289,225), all of
valuation one.
Thus v_p(H_N)<=1 for every odd-square cofactor N and every
prime in this set, so the pure-wild norm is individually
neutral at every ramified level for these primes. The
nonidentity tame factors and unramified coordinates remain
eligible witnesses.

Both ordinary BigInt square tests and positivity tests are
exact. The data reproduce the known complete J_11 count 638,
its 31-digit maximum and all four valuation-three indices.
They also reproduce the modern counts |J_127|=3515 and
|J_83|=43038. The contribution here is the odd-square selection
and its transfer to pure-wild squareclasses, not priority on
enumerating the full J_p. The larger p=397 and p=1277 trees are not used.
Larger prime sets are not covered by inference from these data.
As an independent bounded control, `--small-window` sums the
exact reduced H_N at the 101 odd squares N<=40401. For the
squarefree product M of the 9591 odd primes <=100000 it tests
G=gcd(numerator(H_N),M) and gcd(numerator(H_N)/G,G). The second
gcd is 1 in every case. This checks a larger prime cutoff only
for these 101 indices; it is not a tree extinction proof for
the additional primes.

## In contrast: the septadic band-2 and band-4 witness is tame

For any odd n with leading band 2 or 4 at p=7, every
actual conductor class at 7 is a unit square except
d=3 when 3 divides n. In band 2 the relevant root of
K_m is x=5, and in band 4 it is x=3 with the extra
order-two root of even multiplicity. Both x have order 6.
The leading Frobenius formula represents R_d by
Phi_d(x) up to a nonzero square: the monomial and
even-degree normalizations do not change it. This
resultant argument remains valid when 7 divides d.
For odd e, x^e-1 is never zero and is a nonresidue
modulo 7 precisely when 3 divides e. Thus the
Möbius product for Phi_d(x) has character exponent
```
 sum_(e|d,3|e) mu(d/e) = [d=3] (mod 2).
```
When 3 divides d this is the sum of mu over the
divisors of d/3; otherwise it is empty. The exact
check includes 188 direct-cyclotomic comparisons and
194 actual conductor cells in representative degrees.
In particular #510's ramified-prime witness at 7
arises entirely from the **tame conductor 3**, even
though 7 also divides the degree.

## Verification and remaining gap

Replay `node Yamamura/Research/check_square_cofactor_harmonic_trees.js`.
Use `--survey` for p<=547 except 397 and `--extended`
for 548<=p<=997, and `--more` for 998<=p<=1379 except 1277. Hosted V8 PASS. Lean 4.36.0 compiles `Yamamura.Research.PureWildNormClasses` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.PureWildNormClasses` and `Yamamura.Target`; import/axiom audit clean). First formal
goal: the norm of the uniformizer and principal-unit minimum
comparison after the existing binomial lemma, then the
integer-valued interpolation and finite extinction certificate.
First mathematical gap: whether any odd-square cofactor can
hit the identity threshold at an uncovered prime, and how
to force an uncancelled witness from the remaining tame
or unramified coordinates for every prescribed Q3 degree.

## Lean verification status

`Yamamura.Research.PureWildNormClasses` compiles under Lean 4.36 and is kernel-checked: the contribution dichotomy `u ≥ 2(a−b)+2`, top jump equivalence to `v_p(H_N) ≥ 2`, monotone conductor thresholds, odd pair cancellation parity, exact n = 847 control and survey dimensions. Registered as graph node `pure-wild-norm-classes-input`. The norm/residue bridge from the binomial minimum and mixed tame factors remain unformalized.
