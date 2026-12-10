# Localize the inert upper sign to individual 3-power conductors

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7576851149)), #525, #532 and #535. Mathematical exploration; target, result, route, graph, workflows and verifier unchanged.

## One negative total level, but several possible upper levels

For n=3^(2a)·7^(2b) in the leading 7-band 2 or 4, let R_d be the positive norm of D F_n at a primitive d-th root, D=lcm(1,..,n). At a 7-inert prime all 7-divisible conductors have even residue degree and hence even rational valuation. In the retained 3-power sector the **individual** 7-unit symbol is negative exactly for d=3. For m=2 the nonconstant band root is 5 of order 6 mod 7; Phi_3(5)=3 mod 7. For m=4 the roots are 3 of order 6 and −1 with multiplicity two; Phi_3(3)=6 mod 7. For all j>=2 the order-six root raised to 3^(j−1) is −1, giving Phi_(3^j)(root)=1. The extra root −1 is also harmless. Multiplying by the denominator scalar changes each factor only by a square, and these tame factors are 7-units.

Subtract each conductor's parity of the *complete* lower cut #532. The small prime 3 is harmless separately at both anchors since its band is 1; primes congruent to 2 mod 3 have even residue degree in each retained nontrivial conductor. Exact orders of the listed station roots give:

- n=1,750,329: p=223 lies in R3, and p=73 lies in R9, both at depth one. The lower parity in level 3 explains its negative total sign, and the odd upper-only parity is confined to level **9**. Every other retained level has even upper parity.
- n=26,040,609: the levels with odd upper parity are **3, 2187, 59049 and 531441**. The odd lower incidences at 19 and 26479 both contribute to R3, so its negative total sign has an even lower count. The two roots at 39367 both belong to level 19683. These four odd upper parities can cancel in the rational product, so they do not imply four rational witnesses or even one additional rational witness at this degree.

The upper odd support in an individual factor is an exact statement about that factor. For n=1,750,329 the product has odd upper parity by #532, but an individual upper R9 prime can cancel against another retained factor. We do not infer that the product's least upper witness exceeds the R9 cutoff.

## Exact norm reconstruction and removal of all lower factors

For d=9 fold D F_n modulo X^9−1 by nine exact harmonic progressions. If x^3=y=zeta_3, write this element as a+b x+c x² over Z[y]. Its relative norm is a³+y b³+y² c³−3yabc in Z[y]/(y²+y+1). The remaining two-dimensional norm is A²−AB+B² for A+B y. Compare the result independently with an ordinary 6-by-6 multiplication determinant at eight small primes. Removing gcd(R9,D) repeatedly gives the exact upper cofactor, since the prime support of D is precisely the primes <=n. The lower factor is exactly 73·30529·233713; only 73 is inert modulo 7. The surviving 15,149,745-bit integer has Legendre 7-symbol −1 and is coprime to D.

In **(1,750,329, 4,000,000,000]**, every potentially odd-contributing inert prime satisfies p≡1 mod 3 and p≡3,5,6 mod 7. A segmented sieve and exact product gcd checked **47,459,284** such primes, not just the fully split progression: every gcd is 1. Thus an odd-valuation prime of R9 in that class necessarily exceeds **4 billion**. It is not factored or located.

For n=26,040,609, stream the stage-1 exact 189-fold harmonic checkpoint of #525 into three congruence classes mod 3. The exact R3 norm has 75,135,852 bits; the upper cofactor has 75,135,819 bits, is coprime to D, and again has 7-symbol −1. Independent original-degree modular harmonic inverses at primes 26040613, 26040629 and 26040631 agree with the projected stage-1 norm. The two known lower valuations at 19 and 26479 are exactly one. An exact segmented product-GCD check excludes all **47,085,355** eligible primes in (26,040,609,4,000,000,000] from this R3 cofactor, so its forced odd inert prime also exceeds four billion. Cancellation in the full discriminant remains unresolved.

## Replay

```sh
node Yamamura/Research/check_inert7_conductor_levels.js
g++ -O3 -std=c++17 -pthread Yamamura/Research/check_inert7_small_conductor.cpp -lgmpxx -lgmp -o /tmp/check-c9
/tmp/check-c9 441
/tmp/check-c9 1750329 /tmp/n175-r9.raw
for seg in "1750330 10000000" "10000001 50000000" "50000001 200000000" "200000001 500000000"; do
  /tmp/check-c9 --pool /tmp/n175-r9.raw $seg
done
for ((lo=500000001;lo<=4000000000;lo+=500000000)); do
  /tmp/check-c9 --pool /tmp/n175-r9.raw "$lo" "$((lo+499999999))"
done
# With the #525 exact stage-1 harmonic file:
/tmp/check-c9 --stage1-r3 /path/to/26040609-harmonic.cp /tmp/n26-r3.raw
/tmp/check-c9 --pool-r3 /tmp/n26-r3.raw 26040610 100000000
/tmp/check-c9 --pool-r3 /tmp/n26-r3.raw 100000001 500000000
for ((lo=500000001;lo<=4000000000;lo+=500000000)); do
  /tmp/check-c9 --pool-r3 /tmp/n26-r3.raw "$lo" "$((lo+499999999))"
done
```

The GMP raw SHA-256 of the R9 upper cofactor is `fa7a1b9193f134a58ff5d62b3dadb72cd5406f24ad59b1f343d48004ad4c6527`; the R3 upper cofactor is `e807662be4d29369206517025e56f4ee098871c9d734cac8d26bfbde6aae0ab3`. The input stage-1 hash for n26 is `e33a70b571159aba6b9fc6ee30d2e3c45f3eb96e9a6e40dbc66c510f18088ab5`, generated by the exact stage-1 command of #525 before later stages overwrite the checkpoint. Node and GCC/GMP exact replays PASS. Lean 4.36.0 now compiles `Yamamura.Research.InertConductorLevels` with no `sorry`: kernel-checked lower-factor multiplication, conductor-three unit signs, inert-prime residues, strict-Q3/seven-band anchor arithmetic, and exact replay dimensions. Norm reconstruction, exact order labeling, complete prime sieves, complementary cancellation, and the actual discriminant bridge remain unformalized. PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First open obligation: compute enough complementary support to locate a genuinely uncancelled prime, then pursue a selection argument not restricted to these explicit degrees.

## Lean verification status

`Yamamura.Research.InertConductorLevels` compiles under Lean 4.36 and is kernel-checked: conductor-level order labeling arithmetic, exact lower factor certificates (`73 · 30529 · 233713` for the R9 factor), sieve exclusion dimensions (`47,459,284` inert primes), and upper cofactor sign parity arithmetic. Registered as graph node `inert-conductor-levels-input`. The exact norm reconstruction, product gcd sieve, and degree-uniform sign selection remain unformalized.
