# A joint two-orientation budget at the actual 953²

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#717](https://github.com/porarrirr/yamamura-conjecture/pull/717),
[#719](https://github.com/porarrirr/yamamura-conjecture/pull/719),
[#720](https://github.com/porarrirr/yamamura-conjecture/pull/720),
[#721](https://github.com/porarrirr/yamamura-conjecture/pull/721),
[#722](https://github.com/porarrirr/yamamura-conjecture/pull/722).
Exploration only, no target/route changes.

## Two scalar orientations and one root character

At n=q², let alpha,beta be the actual lower and upper relative
norms to Q(sqrt(q)), in the q=17 mod24 strict-Q3 family. Let g_+
and g_- be the scalar contents of alpha beta and conj(alpha) beta.
Under a rational square hypothesis, #717/#719 give g_+=g_-=5 mod8.
The parity of v_p(g_+) + v_p(g_-) indicates exactly a shared odd
layer prime, for split p (and is zero at inert p). At n=953²,
#722 gives W=17 mod32, so a hypothetical sqrt(W) is ±7 mod16
and has character (2/sqrt(W))=+1.

The actual contact p0=1907 (3 mod8) has two lower depth-one roots
with opposite quadratic labels and no upper contact. In both
orientations each branch has depth 1. Thus p0 contributes residue
3 to each scalar content and character −1 to sqrt(W). The
residual scalar contents each have residue 7, while the residual
root character is −1.

Here an *active site* is an odd prime p not 1 mod8 with at least
one of the following contributions under the square hypothesis:
an odd scalar-content valuation in either orientation; or
p=3,5 mod8 and odd half-total valuation v_p(W)/2. Sites in the
class 1 do not affect this budget, even if they have positive or
odd individual layer valuations.

## Why all of the new active sites are above n

Any scalar parity contribution requires odd residue order modulo
q: at split p depth in each branch is a multiple of the order
modulo q at least, and at inert p it is a multiple of half an
order with 2-part 8. A half-total contribution at a marked prime
requires the order not divisible by 4. These give the union of
the #717 and #722 downwards cuts for **both** orientations:
for p=3,5 mod8 use order dividing 238; for p=7 mod8 use order
dividing 119. The degree of H_b/X must be at least that order,
where b=floor(n/P) and P is the largest power of p at most n.
The exact short gcd with X^n−1 off 1 has no zero at any eligible
p<=n other than 1907; its two divided digits are 551 and 404.
This repeats the union in a single executable check. The prime q
is a unit and all dyadic factors are units.

## Joint conclusion

There must be at least two additional active sites above n. In
fact one of them must be p=3 or 5 mod8 with odd half-total
valuation, to supply the residual root character −1. That site
alone cannot supply the residual scalar residue 7. If there are
exactly two additional active sites r,s, choose r marked with odd
half-total valuation. The complete possibilities are:

* **r is 3 or 5, s is 7 mod8.** Both scalar exponents at r are
  even and both at s are odd. The branch difference at r is
  2 mod4 in both orientations (half-total odd minus scalar even).
* **r and s are the two different marked classes 3 and 5.** At
  each site both scalar exponents are odd. The half-total at s
  is even, since the two marked sites together supply −1.
  The branch difference at s is 2 mod4 in both orientations;
  its minimum depth is odd, so its total depth is at least four.

In particular neither site can be a shared odd prime. Therefore
a shared odd prime in a nontrivial mod-8 class requires at least
**three** additional active sites, all above the degree. This
does not assert such a shared prime exists, exclude shared primes
1 mod8, or rule out a larger cancellation profile. It adds a
joint implication to the individual #717/#722 companion tests.
The three-site lower bound is sharp at the ledger level: after
the actual p0, use abstract rows with residues 3,5,7 mod16 and
lower/upper branch depths respectively (1,0;0,1), (1,0;0,3)
and (1,0;1,0). All three are shared odd; the two scalar residues
are 5 mod8 and the full root is 7 mod16. This is not a realization
by harmonic coefficients.
The finite mod-8 reasoning is uniform whenever the two residual
scalar charges are 7 and the residual root character is negative.

A separate four-prime synthetic regression in Q(sqrt(41)) uses
norm primes 4202501, 15835021, 73755557 and 23258317, all 1 mod
1681 and 5 mod8. Two primes supply the two shared orientations;
two nonshared primes each supply a depth-two defect. Its rational
square-root residue is 1 mod32, and each layer norm is 1 mod32,
matching the independently computed actual 41² residues. This
keeps the new budget from being misread as a universal exclusion:
the model meets the aggregate dyadic conditions, not the actual
harmonic coefficients or a claimed Hasse system.

This is a conditional structural statement; at the individual
degree 953² the independent nonsquare unit at 19 from #717
already precludes a rational square. The purpose of the result
is to distinguish a simultaneous cancellation mechanism from
an example of a single marked local square. The next step is an
actual coefficient-dependent exclusion of one of these support
patterns, not another marginal character.

Replay `python3 Yamamura/Research/check_joint_budget_953.py` and
`python3 scripts/verify.py`. Lean checks the finite ledger, not
the field descent or numerical contact calculations.
