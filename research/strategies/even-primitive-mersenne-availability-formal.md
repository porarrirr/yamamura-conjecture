# Disjoint primitive pools and a strict-Q3 obstruction at 21²

Formalizes the plus-one supply from [#177](https://github.com/porarrirr/yamamura-conjecture/pull/177)
and connects it to the filtered odd-order supply of
[#545](https://github.com/porarrirr/yamamura-conjecture/pull/545).
The residue-to-actual-discriminant step is already verified in
[#544](https://github.com/porarrirr/yamamura-conjecture/pull/544).

Let \(s>1\) be odd, \(n=s^2\), \(m=(n+1)/2\). Every prime divisor
of \(m\) is 1 modulo 4, by the square root of −1 given by \(s\).
Each nontrivial squarefree \(d\mid m\) provides a different prime
\(p\equiv3\bmod8\) with exact order \(\operatorname{ord}_p(2)=2d\).
The source is the exact congruence \(\Phi_{2d}(2)\equiv3\bmod8\)
for odd squarefree \(d\), versus 1 for nonsquarefree \(d\).
The \(p\equiv5\bmod8\) alternative would require the order to have
at least two powers of 2, contrary to its divisibility by \(2d\).
A prime \(p\equiv3\bmod8\) cannot divide \(d\), so there is no
imprimitive exception in this pool.

At these even-order probes, \(2^{n+1}=1\). With the prime-to-\(p\)
part \(N\) of \(n\), Frobenius gives \(2^N=2^n\), even if \(p\mid s\).
Thus the band-two geometric sum is \(1/2\bmod p\), a nonsquare.
Combined with the complementary odd orders from #545, the unconditional
candidate count is at least
\[
 (2^{\omega(s)}-1-|{\cal E}(s)|)+(2^{\omega(m)}-1).
\]
No prime can be counted twice because its exact order is either odd or even.

**Pointwise obstruction, not a counterexample to Yamamura.**
At \(s=21\), \(n=441\) lies strictly in Q3 and \(m=221\). The odd orders
to test are \(3,7,21\), and the even orders are \(26,34,442\).
A probe in band has \(p\le220\), \(1\le e<9\).
The kernel-checked finite census rules out every prime and exponent
for both restricted pools, even using the weaker condition \(2^D=1\)
in place of exact order \(D\). The ordinary second-band criterion
does work at \(p=13,e=2\): its residue is 2, a nonsquare modulo 13,
and the already-verified [#542](https://github.com/porarrirr/yamamura-conjecture/pull/542)
row applies to this degree. This is not a newly solved individual degree.

Replay: `python3 Yamamura/Research/check_even_primitive_pool.py`,
then `python3 scripts/verify.py`.
Next obligation: use other exponent shapes or an unrelated discriminant
argument for residual degrees; these two large order pools alone
cannot yield a uniform pointwise proof.

## Structural placement cut for large even-order indices

Write \(n+1=2dm'\), with \(d\equiv1\bmod4\), and suppose a plus-one
detector has exact order \(2d\). If \(m'\le4d\), it can only be used at
\(e=1\). Indeed \(p=2dt+1\) for \(t\ge1\), so already \(2p^2>n\).
The two band inequalities and the negative character condition force
\[
 t\equiv1\pmod4,\qquad 2t<m'\le3t.
\]
Lean verifies these implications and excludes all such placements at
\(m'=1,5,17\) for \(d\ge5\). For \(m'=13\) the sole candidate is \(t=5\).
If \(3\mid s\) and \(n=s^2\), the corresponding \(p=10d+1\) is a multiple
of 3 greater than 3, so this quotient is also excluded. The three
even-order options at \(s=21\) have complementary quotients 17, 13, and
1, explaining the finite obstruction structurally. Smaller indices,
larger complementary quotients, and unrelated detector choices are not
excluded by this cut.

## Lean verification status

`Yamamura.Research.EvenMersenneAvailability` compiles under Lean 4.36 and is kernel-checked: the mod-8 cyclotomic dichotomy, even-level negative factor extraction, primitive even-order detector existence (`p ≡ 3 mod 8` of exact order `2d`), the many-detector supply bound, half-successor of odd squares, joint cardinal lower bound without double-counting, and the plus-one geometric residue `1/2` including ramified probes. Registered as graph node `even-mersenne-availability-input`. Band placement cuts and uniform detection remain partially prose.
