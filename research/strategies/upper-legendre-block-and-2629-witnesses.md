# An upper-block witness at 235² and three exact local valuations at 2629²

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7582774928)), #539/#541/#543, #556 and #564. The character projection is the existing squareclass mechanism; the new data here are exact discriminant witnesses, not merely exclusions of candidate support at conductor \(47^2\) or \(239^2\). No priority or first nonsquare coverage claim for either degree.

## General modular certificate

For \(n=(a q)^2\), with distinct odd primes \(a,q\), put \(L=\operatorname{lcm}(1,\ldots,n)\), \(A=L F_n\), and \(R_d=\operatorname{Res}(\Phi_d,A)>0\). For odd square \(n\) the rational discriminant has the squareclass of \(\prod_{1<d\mid n}R_d\). The divisors not divisible by \(q\) are exactly \(a\) and \(a^2\). Write \(U_d\) for the part of \(R_d\) supported at primes greater than \(n\).

If \((U_a U_{a^2}/q)=-1\), there is a prime \(p>n\) with \((p/q)=-1\) of odd valuation in \(R_a R_{a^2}\). At every other conductor \(d\), \(q\mid d\), so \(\operatorname{ord}_q(p)\) is even by Euler's criterion, and \(\operatorname{ord}_d(p)\) is then even. For \(p>n\), the valuation of the cyclotomic norm is a multiple of this residue degree. Thus there is no cancellation of the odd valuation in the full product, and its parity is also the parity for \(\operatorname{disc}(F_n)\). Lean proves the negative-character-to-prime implication on a natural factorization and its parity-preserving complementary-product form. The cyclotomic residue-degree and discriminant bridges here are the paper application of the cited reductions.

The upper character can be computed without ever constructing \(L\) or either enormous integer norm. For \(p\le n\) let \(e\) be maximal with \(p^e\le n\), and \(b=\lfloor n/p^e\rfloor\). Compute the resultant of the \(p\)-integral polynomial \(p^e F_n\) modulo \(p^k\) by folding modulo \(Y^d-1\). If \(j=p^v i\), \(p\nmid i\), its coefficient is \(p^{e-v}i^{-1}\); only \(v>e-k\) matters. The normalization replaces \(A\) by a unit multiple at \(p\). It preserves valuations and multiplies the angular unit by a square modulo \(p\) because \(\varphi(d)\) is even. Thus the normalized norm gives the character of the angular unit at \(q\), even if the norm were divisible by \(q\).

To remove the remaining lower part for the character, consider only primes \(p\ne q\) with \((p/q)=-1\). The prime 2 never contributes (the maximum power of 2 gives a single monomial), and \(p>n/2\) is Band 1, also a monomial. For every other eligible prime use the leading digit polynomial \(H_b=\sum_{j=1}^{b}X^j/j\): the reduction of \(p^e F_n\) is \(H_b(X)^{p^e}\). At \(p\nmid d\), a necessary condition is \(\operatorname{ord}_d(p)\le b-1\) since \(H_b(0)=0\); exact gcd with \(\Phi_d\) tests all remaining p. At the ramified prime \(p=a\) the reduced cyclotomic roots of these two conductors are just 1, so use \(H_b(1)\). Recover the valuation from the first nonzero norm residue modulo a power of \(p\), and flip the angular sign exactly for odd valuations at the counted nonresidues. This is complete for the stated finite range; no omitted prime can change the sign.

## Exact results

**235² = 55,225, \(q=47\).** The two normalized residues modulo 47 are 26 and 33, both nonresidues. The complete lower nonresidue check finds only \(p=11\) to odd order (valuation one in \(R_5\)). The upper characters of \((U_5,U_{25})\) are consequently \((+1,-1)\). Hence **some \(p>55{,}225\) with \((p/47)=-1\) has odd valuation in the full rational discriminant**. No prime is identified by this existence proof. An independent optional replay constructs the whole norms (318,557 and 1,592,789 bits), strips the full lower primorial and confirms both upper characters, with lower parts 1111 and 1. Upper SHA-256 (unsigned big-endian): `1d36dec30366310d455ae8898f2f54d010f83488b8eb5b5612d349d7a434d416`, `e88f83aa5c13cb69e4d8d027dad2493073f99ff78fe6427bf8713cd9e2527176`.

**2629² = 6,911,641, \(q=239\).** The analogous upper characters are \((+1,+1)\), so this upper-character method does **not** force a prime greater than \(n\) here. It instead exposes three below-degree primes \(89,8537,840709\) with valuation one in the actual \(R_{11}\). At each, the checker computes the normalized resultant modulo \(p^2\) and confirms that it is a nonzero multiple of \(p\). The leading order test excludes the other conductors with residue degree greater than \(b-1\). For every remaining conductor \(d\), test primitive roots by taking \(\gcd(H_b,X^d-1)\) and removing its gcds with \(X^{d/\ell}-1\) for all primes \(\ell\mid d\). This enumerates exactly the proper-order alternatives since \(p\nmid d\) and \(X^d-1\) is separable. All seven complementary conductors are units at each of the three primes. The square prefactor has even valuation (it is not generally a unit for \(p\le n\)). Thus for the full discriminant the **valuation parity is odd at all three primes**. More precisely the exponent in the integer product is exactly 1, so the rational discriminant valuation is \(1+(1-n)v_p(L)\), equal to \(-20{,}734{,}919\), \(-6{,}911{,}639\), \(-6{,}911{,}639\), respectively. This distinction is essential: the rational discriminant is not the denominator-cleared norm product.

Neither calculation proves the existence of a witness at every odd square in Q3, nor identifies an above-degree witness at 2629².

## A fixed progression of prime multipliers

There is a uniform consequence of the **unstripped** character, which does not require the finite lower-prime sweep. Fix any odd prime \(a\). Define \(b=a^2\), \(D=\operatorname{lcm}(1,\ldots,b)\), and the fixed integer
\[
 T_a=\prod_{d\in\{a,a^2\}}\operatorname{Res}(\Phi_d,D H_b).
\]
For every prime \(q>a^2\) with \((T_a/q)=-1\), the rational discriminant at \(n=(aq)^2\) is nonsquare. Indeed \(q^2\le n<q^3\), so \(e=2\) and the leading digit is exactly \(b\). The unstripped block character \((R_aR_{a^2}/q)\) is \((T_a/q)\) by the leading reduction and the even degrees of the two cyclotomic factors. This forces some prime \(r\ne q\) with \((r/q)=-1\) of odd valuation in that block. No lower bound on \(r\) is claimed. For every complementary conductor \(d\), the prime-to-\(r\) part of \(d\) still contains \(q\). The residue degree at \(r\) in \(\mathbb Q(\zeta_d)\) is the multiplicative order at this prime-to-\(r\) part, so it is even. This argument also treats \(r=a\), which can ramify in some complementary conductors: the absolute norm valuation is still a sum of ideal valuations times residue degrees, without any assumption of unramifiedness. Therefore the odd valuation survives in the full product.

For \(a=11\) and \(q_0=239\), small exact Band-121 resultants give characters \((-1,+1)\) and a positive 20,734-bit \(T_{11}\). Thus this proves the indefinite family \(n=(11q)^2\) for **all primes** \(q>121\) with \(q\equiv239\pmod{4T_{11}}\). Quadratic reciprocity makes the sign constant on the progression, whose residue is coprime to the fixed modulus. Infinitely many degrees in this progression are strict Q3: for each sufficiently large \(k\), the admissible prime interval has endpoints \(\sqrt{(3/2)2^k}/11\) and \(\sqrt{(7/4)2^k}/11\). Their ratio is the fixed number \(\sqrt{7/6}>1\), so the prime number theorem for a fixed arithmetic progression supplies primes in these intervals. This does not claim any effective starting \(k\), or coverage of all prime multipliers.

## Replay

```sh
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 Yamamura/Research/check_upper_block_odd_witness.py --whole-exact
lake exe cache get
lake env lean Yamamura/Research/UpperBlockOddWitness.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

Lean 4.36.0 ordinary project verifier PASS (4,216 jobs, kernel replays of the new module and fixed Target, and audit); eight repository tests passed. The combined exact run used Python 3.12.16, python-flint 0.9.0 and SymPy 1.14.0 and took 41.94 s (95,176 KiB peak RSS). The finite arithmetic is exact Python/FLINT, separate from Lean. No modifications to the target, result, proof graph, workflow or verifier. First unresolved obligation for the general route: prove that every still-unresolved degree has a negative block character or an actual local witness; the positive upper chars at 2629² are a concrete reason not to assert a universal negative-sign rule.

## Lean verification status

`Yamamura.Research.UpperBlockOddWitness` compiles under Lean 4.36 and is kernel-checked: negative-character prime extraction and its survival under even complementary valuations. Registered as graph node `upper-block-odd-witness-input`. The uniform multiplier family construction and the actual witness applications remain unformalized.
