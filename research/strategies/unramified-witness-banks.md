# Retain unramified witnesses while every ramified prime escapes

Refs #1 (scope comment 7566089856), #338/#448/#481/#483.
Exploration, positive infinite families from exact finite templates.
This is not a selector for arbitrary degrees.

## Lead-band period

For a fixed odd prime p and odd square n in band
m p^e <= n < (m+1) p^e, e=floor(log_p n), set
K(X)=m sum_(i=1..m) X^(i-1)/i over F_p, monic. Here 1<=m<p.
Let G_n=1+X+...+X^(n-1). The leading normalized resultant unit,
when nonzero, has the same quadratic character as

    u(n)=Res(K,G_n).

Indeed p^e F_n=(X K/m)^(p^e) mod p. In the resultant of G_n
with this expression, Res(G_n,X)=1 as n-1 is even and
G_n(0)=1, the power of m is even, and reversal has sign
(-1)^((m-1)(n-1))=1. Frobenius to exponent p^e preserves
character and zero. The rational discriminant's remaining sign,
n factor and power of p are squares. Thus nonzero nonsquare u(n)
is an actual local witness without a higher-digit hypothesis.

In A=F_p[X]/(K), G_n depends only on n modulo the exact period
L=ord(X in (F_p[X]/((X-1)K))^*). Indeed G_L=0 mod K iff
X^L-1=0 mod (X-1)K. Both rings have X invertible, and
G_(n+L)=G_L+X^L G_n. This works when K contains X-1 or is
nonseparable. For m>=2, an explicit multiple of L is
p^c lcm_(1<=j<=m-1)(p^j-1), where c is least with p^c>=m:
all irreducible degrees are <=m-1 and Frobenius covers every
multiplicity in (X-1)K. Divide that multiple by prime factors
using the G test to compute the exact period. No reliance on a
prime-root progression modulo a guessed p-1 for higher bands.

## Transfer theorem (positive lower density)

Fix an odd square N, an exponent a>=1 and a template prime r_0>N
such that n_0=N r_0^(2a) is strictly in the third dyadic quarter.
Let S be finite odd auxiliary primes. Require:
1. At all primes in S or dividing N, n_0 lies strictly inside
   a first-band interval, and r_0 is not in S.
2. At r_0 the fixed cofactor values B_d=Res(Phi_d,H_N), d|N,
   meet the unit and square tests of #483 (unit at d=1; unit
   square at each d>1).
3. For each prime p in a nonempty finite witness set W, p is odd,
   p does not divide n_0, and n_0 lies strictly in band m_p with
   u_p(n_0) a nonzero nonsquare. The corresponding exact period
   L_p is coprime to r_0.

Then a set of primes r of positive lower relative density among
all primes gives n=N r^(2a) in the third dyadic quarter such that
* all cyclotomic factors are local squares at every odd prime in
  S or dividing n;
* each p in W is unramified for the degree (p does not divide n)
  and is a genuine nonsquare witness for the full discriminant.

Here “unramified” only means prime to the degree in this
research terminology; it does not assert unramifiedness in
the splitting field of F_n.

To see this, use a single fixed progression r=r_0 modulo M:
include the conductors of the quadratic characters of all
B_d for d>1, and all L_p. The class is reduced because the
cofactor conditions give units at r_0 and assumption 3 gives
the remaining coprimalities. Omit finitely many exceptional
primes (including numerator/denominator primes of B_1).
Thus the signs of B_d at r match those at r_0 and
N r^(2a)=n_0 mod every L_p. The moving prime r is square
factor by factor by #483. The prime-to-r conditions only
require a sufficiently small fixed-width interval for log n
around the translate of log n_0, shifted by a homogeneous
simultaneous near-return of the frequencies 1/log p for
p=2 and p in S, W or dividing N. This preserves all labels,
including different bands at different primes.

For the density conclusion, in the compact closure of the
real-time torus orbit choose a finite cover by sufficiently
small translates of the identity neighborhood, centered at
orbit times t_1,...,t_k. For every real t, some t-t_i is a
sufficiently good homogeneous near-return. Thus such returns
have bounded gaps, without any independence assumption.
For r in a bounded-factor interval below X one can always
fit one of the fixed-ratio subintervals corresponding to a
return (apply the preceding cover with a fixed offset from
log N+2a log X to leave upper margin). The fixed-modulus prime
number theorem in AP then gives >> X/log X acceptable primes
up to X, with constants depending on the finite template.
No asserted uniformity over templates or logarithmic
frequencies.

## Exact templates

The four rows below give simultaneous witnesses, not
alternative conditions; all rows have a=1.

| N | r_0 | n_0 | S | W |
|---:|---:|---:|:---|:---|
|9|2381|51022449|5,7|11,29,61|
|25|4027|405418225|3,7,11|13,43|
|49|2897|411237841|3,5,11|109,113|
|225|5413|6592628025|empty|13,37,67,73,229|

For the last template, the five bands are 8,2,4,3,2 and the
exact periods are 1092,36,4488,888,76 respectively. In that
family the three ramified primes 3,5,r never witness, yet
all five named primes do.

Replay `node Yamamura/Research/check_unramified_witness_banks.js`
checks 12 actual prime rows and independently walks 20,994
finite-ring points to certify the first returns and the
compressed residues. It checks cofactor units and band
membership for each template. Lean, Mathlib cache, repository
Lean 4.36.0 compiles `Yamamura.Research.UnramifiedWitnessBanks` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.UnramifiedWitnessBanks` and `Yamamura.Target`; import/axiom audit clean).
the geometric-sum recurrence and its resultant squareclass
bridge. Still missing: a witness for each degree rather than
positive-density families in particular inflations.

## Lean verification status

`Yamamura.Research.UnramifiedWitnessBanks` compiles under Lean 4.36 and is kernel-checked: geometric-sum period cycling `z^(a+ke) = z^a`, simultaneous recurrence closure at coprime period products, template dimensions, and Euler nonsquare seed certificates at 13 and 37 — the stated first formal goals. Registered as graph node `unramified-witness-banks-input`. The resultant bridge, fixed-modulus AP prime distribution, and density arguments remain unformalized.
