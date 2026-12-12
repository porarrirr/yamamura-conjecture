# Transport actual local collisions while making fresh global layers independent

[Scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7649734307).
Refs #693, #741, #744, #758, #760, #761, #763. Mathematical exploration on
the fixed target. This is an inflation theorem for arbitrary
templates with specified finite precision, not a conclusion for
an arbitrary prescribed *final* degree.

## Statement

Let \(m>1\) be an odd square strictly in Q3, and \(a\ge1\)
fixed. Choose a finite set \(T\) of primes \(p\le m\) with
\(p\nmid m\), and for each a precision \(1\le h_p\le
\lfloor\log_p m\rfloor\). Also fix any finite forbidden prime
pool \(S\). There is a set of primes \(q\) of positive lower
relative density, with \(n=mq^{2a}\) in Q3, such that:

1. At each \(p\in T\), after normalization by the maximal
   \(p\)-power in the denominators, the actual old critical
   values on \(\mu_m\setminus\{1\}\) for \(F_n\) agree with
   those of \(F_m\) modulo \(p^{h_p}\), in every unramified
   root-of-unity extension. Thus every depth below precision,
   its first nonzero digit, and its old conductor label
   are preserved. If all old depths are below precision,
   the old packet's full local squareclass is preserved.
2. The \(2a\) actual new grouped packets (conductors with fixed
   \(q\)-exponent \(i=1,\ldots,2a\)) are locally square units
   at every prime of \(T\cup S\) and at the degree primes.
   No Band restriction at the additional pool \(S\) is needed.
3. These \(2a\) rational packet squareclasses are independent;
   the full discriminant also has a nonsquare unit at a
   separate auxiliary prime. In particular every nonempty
   product of new groups has an odd rational valuation
   outside \(T\cup S\) and the degree primes.

In the actual template of #758 this preserves the two shared-odd
and difference-two configurations while obtaining independent
new squareclasses beyond *any* fixed forbidden pool. It is not
a proof that the original template is nonsquare from these two
places, nor that q can be prescribed. The condition \(p\nmid m\)
is for the old-root transport assertion, not for the fresh erasure.

## 1. Short normalized polynomial transport

At fixed \(p\in T\) let \(\nu_0=\lfloor\log_p m\rfloor\) and
\(h=h_p\), \(U_0=p^{\nu_0-h+1}\), \(t=\lfloor m/U_0\rfloor\).
For a final degree \(n\) with largest \(p\)-power \(p^\nu\)
put \(U=p^{\nu-h+1}\). If \(\nu\ge h\), only the terms
with denominators divisible by \(U\) survive modulo \(p^h\)
in \(p^\nu F_n\), and its constant vanishes. Thus the
actual value at a root of unity \(z\) is congruent to
\[
  \sum_{j=1}^{\lfloor n/U\rfloor} \frac{p^{h-1}}{j}\,z^{Uj}
        \pmod{p^h}.
\]
Every surviving coefficient is \(p\)-integral; \(j<p^h\).
The \(p\)-integral zero of the constant term uses \(\nu\ge h\),
including at the template.

Require \(\lfloor n/U\rfloor=t\) and
\(\nu\equiv\nu_0\bmod\operatorname{ord}_m(p)\).
Then \(U\equiv U_0\bmod m\), and the displayed evaluations
agree on every \(m\)-th root. Clearing denominators with
\(L_n\) instead of \(p^\nu\) changes each old local value
by the same unit. On the old norm of even degree \(m-1\)
that scale is a square, so it does not affect its local
squareclass. This does not identify individual relative
norm units after an arbitrary nonsquare change of scale.

The two requirements are open phase conditions on \(\log n\)
modulo \(\operatorname{ord}_m(p)\log p\), around the template
phase. Indeed \(p\nmid m\) and \(U_0\ge p\) place \(m\)
strictly inside its digit window, and strictly inside the
maximal-\(p\)-power interval. Include the dyadic Q3 clock.
Fixed compact-torus recurrence gives arbitrarily large real
reference sizes satisfying all these phases, and bounded-gap
log windows of fixed width around the reference. We never
assume the reciprocal logarithms are independent.

By #763, impose \(q\equiv1\bmod R\), where \(R\) includes the
phase-free finite moduli
\(p\operatorname{lcm}_{1\le j\le p-2}(p^j-1)\)
at every odd prime in \(T\cup S\cup\{p:p\mid m\}\).
Take \(R\) even; the dyadic squareclass erasure needs nothing
further for \(m\ge9\). This is independent of the old phase
conditions. At the new degree prime \(q>m\) the digit is
\(H_m(X)\); every new polynomial reduces to a power of
\(X^m-1\). The fixed resultant of \(H_m\) with \(X^m-1\)
is nonzero, so discard its finitely many prime factors.
For example \(H_m(z)/z\) is zero-free on the closed unit
disc by the positive coefficient-difference argument of
#744: multiply by \(1-z\), and equality of real parts at a
putative zero would force \(\Re z=1\), where \(H_m(1)>0\).

### The unramified fresh trace forms are hyperbolic

At any odd \(p\nmid n\) where #763 makes the fresh stationary
norm a square unit, the entire new part of **both** harmonic
trace forms of #693 is hyperbolic over \(\mathbb Q_p\).
Here we use the **combined** new part \(B=(X^n-1)/(X^m-1)\),
not each packet's Hasse sign separately.

The étale algebra given by \(B\) is unramified and its natural
integral order is unimodular: \(B\bmod p\) is separable.
The two weights \(A(z)\), \((1-z)A(z)\) become units after
the common normalization by \(p^\nu\) and a harmless unit.
All evaluations of the normalized \(A\) on fresh roots are
units by #763; \(z\) cannot reduce to 1 on this factor.
The corresponding integral trace pairings are unimodular;
at odd \(p\) they diagonalize with unit entries, so have
Hasse invariant \(+1\). Their determinant squareclasses are
the algebra discriminant times the two weight norms.
The algebra discriminant is already square over \(\mathbb Q\):
the discriminant of \(X^d-1\) has squareclass
\((-1)^{(d-1)/2}d\) for \(d\) odd, so the quotient for
\(d=n,m\) is square (the cross resultant is squared).
The extra weight has norm \(B(1)=n/m=q^{2a}\), a square.
The normalized \(A\)-norm is a square unit by hypothesis;
the same is true after multiplying by the global unit in
\(L_n/p^\nu\), as the block dimension is even.
Thus the fresh forms have dimension \(n-m\equiv0\bmod8\),
square determinant and positive Hasse invariant, exactly
those of a sum of hyperbolic planes. The standard local
classification at odd primes gives the claim; multiplying by
a nonzero scalar also preserves hyperbolicity.

Consequently there is no fresh cross-term in either Hasse
invariant. On the old algebra the normalized weights are
isometric to the template weights if every old depth is
less than \(h_p\): congruence makes their componentwise
ratios in \(1+p\mathcal O\), hence local squares. At the
locally square marked places their *unnormalized* Hasse
signs also agree: the remaining change is a common unit
\( (L_n/p^\nu)/(L_m/p^{\nu_0})\), whose scale correction
has all odd-prime unit Hilbert symbols trivial and whose
determinant valuation is even. Thus this theorem also
applies to the marked three-place Hasse template of #760
as a written application, not an additional exact replay.
This does not assert the entire global collision support
or preserve ramified Hasse signs.

If 2 is included in \(T\) at precision \(h_2\ge3\), the same
hyperbolicity conclusion also holds for the fresh block at 2.
All normalized old weights are units in unramified extensions;
their componentwise ratios lie in \(1+8\mathcal O\) and are
squares by Hensel. The remaining odd scalar does not change
the old Hasse signs, because the rank is a multiple of eight
and its dyadic determinant is a square. The full normalized
trace forms at the two strict-Q3 sizes have the same known
dyadic signs \((-,+)\) by #693, and all determinants are squares
there. Orthogonal subtraction therefore makes the fresh Hasse
sign \(+1\) for both weights. In dimension divisible by eight,
the hyperbolic space has square determinant and Hasse \(+1\)
also over \(\mathbb Q_2\); the local classification applies.

### Uniformity for bounded-degree trace weights at odd primes

The last argument is not restricted to the two particular
weights \(1\) and \(1-X\). At a fixed odd \(p\nmid n\), take
any fixed polynomial or Laurent rational weight whose numerator
and denominator, after an individual rational scaling, have
nonzero reductions of bounded degree \(D_0\). In the common
phase-free modulus replace \(p-2\) by \(\max(p-2,D_0)\).
For a polynomial \(g\) with leading coefficient \(u\ne0\)
modulo \(p\), write \(\bar g=X^j g_0\) with
\(c=g_0(0)\ne0\). At a fresh packet the character of the
\(g\)-norm is \(+1\) in the plus case and \((u/c\,/p)\) in the
minus case. This repeats exactly the geometric-sum evaluation
of #763 on the nonzero roots of \(g\): in the minus case
their product is inverted to an odd power and the two
\((-1)\)-factors cancel. In either case the packet is a
unit and the *combined* \(2a\) packets have square norm.
The \(X^j\) factor has norm 1, and a uniform scalar or
denominator can be removed and restored without changing
hyperbolicity. Thus the fresh part of every such bounded-weight
trace form is hyperbolic simultaneously. The same old-component
transport applies wherever the old weights make the form
nonsingular. At locally square marked places this adds no
odd-place Hasse contribution for any of these tests.

This is a constraint on finitely bounded local tests, not
on weights, moduli or primes chosen adaptively without bound
from the actual final degree. Ten direct polynomial-weight
norm checks include a negative branch whose individual
characters are negative and combined character positive.

## 2. Compatible rank probes using *blocks* of cubic seeds

Here is why the potentially large modulus \(R\) need not
destroy the global independence witnesses. Put \(x=2^m\)
and \(C_j=\Phi_6(x^{3^{j-1}})\) for \(j\ge1\).
As in #741, \(v_3(C_j)=1\) and \(C_j\equiv1\bmod8\);
hence it has some odd prime exponent outside 3. Any such
prime has \(\operatorname{ord}_{\ell}(x)=2\cdot3^j\):
the cubic identity sends \(x^{3^{j-1}}\) to an element
of exact order six when \(\ell\ne3\). Distinct levels
therefore share no prime outside 3, and none of those
odd private primes occurs in \(C_0=3(x+1)\).
Choose \(e\) large enough that the private primes from
\(C_{ie}\), \(1\le i\le2a\), all exceed every prime divisor
of \(R\); it suffices that \(2\cdot3^e\) exceeds them.

At an auxiliary Band-2 prime \(r\), impose
\(q\equiv3^e\bmod(r-1)\). Then the characters of the
actual fresh grouped packets are those of the consecutive
blocks
\[
          \prod_{j=e(i-1)+1}^{ei} C_j,\qquad 1\le i\le 2a;
\]
the old packet has character of \(C_0\).
Indeed at \(-2\) the geometric packet value is the
ratio \((2^{m3^{ei}}+1)/(2^{m3^{e(i-1)}}+1)\),
and the even degree discards the residual scalar square.
All divisions are valid after excluding the finitely many
seed factors. This block design supplies free private prime
coordinates even if the first several seeds meet \(R\).

Choose \(r\equiv3\bmod4\), \(r\equiv2\bmod3\), and
\(r\equiv2\bmod\ell\) at every odd \(\ell\mid R\).
Fix the remaining residues at old and nonprivate seed factors
in the same way for each probe. These choices fix the old
character, say \((-1)^\tau\); only the selected private
prime residues are used to prescribe the new rows via
quadratic reciprocity. Choose \(2a\) independent binary
rows, at least one whose row sum is not \(\tau\).
If \(\tau=0\), the identity matrix suffices; if \(\tau=1\),
replace the first row by its sum with the second.
This proves both the fresh rank and a negative full
character at an actual auxiliary prime.

Using the arbitrary large reference sizes from Section 1,
select all these probes in a common Band-2 interval
\((X_*/3,X_*/2)\) by PNT in the fixed CRT classes.
Holding the probes fixed, set \(A=\operatorname{lcm}_r(r-1)\).
The desired progression \(q\equiv3^e\bmod A\) is reduced
because \(3\nmid A\); it is compatible with \(q\equiv1\bmod R\)
because \(A\) has 2-part two and no common odd prime factor
with \(R\). Add the fixed probes' clocks to the old-phase
recurrence, shifted to this same reference. Under
\(n=m q^{2a}\) the log windows become fixed-width bounded-gap
windows for \(q\), and the reduced progression is fixed.
PNT in that progression gives positive lower relative
density: every large upper endpoint has a full such
prime window within a bounded multiplicative distance.
No scheduling assumption is made with growing moduli.

## Verification and limits

Run python3 Yamamura/Research/check_transport_actual_cancellation_profile.py.
It constructs one **838361-bit** actual inflation of the
#758 template using an integer \(q\) coprime to \(m\)
(the local formula does not require \(q\) prime).
All fresh packet residues at \(3,5,7,131,211,179\) are
1, independently checked on every leading digit's irreducible
factors, and the old ledger still gives 60 and 120 at
the two collision sites and the independent 159 at 179.
No primality or global packet rank of that very large
integer multiplier is claimed.

A separate exact **prime** fixture is \(m=25,q=1115084881\).
The \(q-1\) factorization certifies primality by the Lucas
test. The degree \(31085357295869604025\) is strict Q3;
at the actual probes 83 and 23 the fresh parity rows are
\((1,0),(1,1)\), the old character is positive,
and there is a negative full character. At the fixed primes
3 and 5 the fresh packet residues are 1; the old local
squareclass at 3 is unchanged. No claims beyond these
two fixture checks are taken from floating search. Six direct
finite-field Gram matrices independently check the fresh block
rank/determinant at 25,49,169 (including 25 where the two
fresh packet characters are separately nonsquare).

Lean checks the torsion exponent transfer, entire short
evaluation transfer, and exact fixture arithmetic.
The normalized coefficient cut, fresh sign formulas and
log-window/rank arguments are written mathematics.

The remaining pointwise goal is to force a surviving
obstruction for every *prescribed final* degree. This
construction exhibits independent global obstructions with
controlled genuine local cancellations; it does not turn
the construction of favourable multipliers into a theorem
about a multiplier the problem gives in advance.
