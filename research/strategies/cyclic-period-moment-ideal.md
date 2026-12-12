# Synchronized cyclic-period ideals and two private prime-square packets

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7632277513)), #305, #658, #660, #663, #671, #673. Exploration, actual constant-one polynomial. This is not a general selector.

## Exact norm-depth of a same-place ideal

Let q be odd prime, K=Q(zeta_(q²)), A=L_(q²) F_(q²), H a subgroup of the order-(q−1) Teichmüller subgroup, and E=K^H. Write ℓ=|H|. Use the moments of #660
```
B_j = Tr_(K/E)(zeta_(q²)^j A(zeta_(q²))),  0<=j<ell,
I = (B_0,...,B_(ell-1)) in O_E.
```
For each rational p≠q with H contained in <p mod q²>, every prime ᵔ of E above p has a single prime above it in K with relative residue degree ell. In a splitting unramified extension the moment matrix on the ell different conjugates is a unit Vandermonde, including if p divides ell. Thus the valuation of the ideal I at that place is the full depth of A at the corresponding prime of K. The exact rational identity is
```
v_p(N_(K/Q)(A)) = ell * v_p([O_E:I]).
```
Indeed the left sums the same depths with each E residue degree multiplied by ell. With a subset of moments the resulting ideal is smaller, so the index is only an upper bound; an index of one already rules out all primes of that order sector. For p with H not contained in <p>, equality is not claimed.

We compute the ideal index of the subset used, not just the gcd of two rational norms. Put D=gcd(|N(B_0)|,|N(B_1)|). The two adjugate matrices show that D times every basis vector belongs to the sum of the two column images, by Bézout. It is therefore exact to take a Hermite normal form after adding D times the basis and reducing all columns modulo D. If D is 1, no HNF is required. This certifies **same-place** nonvanishing without factoring D. For actual q=47, the maximal-order norms have gcd 67, but the ideal has index 1. At q=59, the order-29 subgroup's norm gcd is 20,396,149 = 53^3·137, yet the two-moment ideal again has index 1. These rational-norm candidates really are in the intended order classes (46 mod 47² and 29 mod 59² respectively); they are not common-place zeros. Other existing bounds may already eliminate them as discriminant witnesses.

## Small cyclic period multiplication tables

For the full Teichmüller group use a basis 1, G_0,...,G_(q−2), with
`G_i=sum_(h in H) zeta^((1+iq)h)`. The only orbit relations are the lower multiples-of-q orbit sum = −1 and sum_i G_i=0. The product G_0 G_d is obtained from q−1 integer exponents 1+(1+dq)h; each contributes one orbit sum (or the value −1 or q−1 in the lower or zero case). The automorphism 1+q shifts both indices, so a single table of q² entries gives all products. This avoids convolution with full degree q² and avoids solving for arbitrary symbolic Gaussian periods.

The Gram block has entries q(q−1) on the diagonal and −q off it, by summing exponents modulo q and q²; the constant is orthogonal to every G_i and has trace self-pairing q. The determinant is q^(2q−2), using det(q I−J)=q^(q−2) in size q−1. Thus the lattice has no index at p≠q in O_E; the HNF method is exact away from the ramified degree prime.

For q≡3 mod4 and the odd subgroup of order (q−1)/2, add the lower quadratic period L_0 and use two rows of upper periods indexed by the signs ±1. The relation L_0+L_1=−1 removes a lower entry and one upper pivot per row is removed using sum_i G_(sign,i)=0. The lower 2-by-2 trace block has entries 2q, −q, −q(q−1)/2, and determinant −q³. The upper block pairs the two rows with off-diagonal blocks q(qI−J) and zero diagonal blocks; the absolute overall determinant is q^(4q−3). This yields the same prime-to-q basis guarantee. The upper period G_(+,0) has trivial stabilizer: complex conjugation exchanges the rows and the cyclic q-action shifts the entries within a row. For the full group case nonconstant G_0 already generates its field of prime degree q.

For either basis, take the characteristic polynomial of multiplication by the generating period. Use its Krylov matrix to change the large moment coordinates into powers of the generator; the exact norm is a polynomial resultant divided by the common denominator to the field degree. This computes the same norm as an integral multiplication determinant, compared exactly at independent finite cases. The small transform is especially helpful when the input harmonic coefficients are large. All ideal/lattice conclusions are prime-to-q; normalized A itself is a unit at q on the two packets since only its top monomial survives.

## Applications to actual degrees

* At q=59 and q=83 the order-(q−1)/2 upper moment ideal already has index 1 with two moments. Thus neither order 29 nor 58 can occur in the upper packet of 59²; neither 41 nor 82 can occur at 83². An order jump is excluded independently by #660. For these safe q the only remaining upper residue orders are one and two. For 59², the independent replay of #671 gives content one of the imaginary quadratic **top** norm, excluding every inert prime, and hence order two (−1 modulo 59 is a nonresidue). The smaller lower reciprocal gcd at 59² is one; its order-29 subgroup ideal also has index one. Consequently **every** prime divisor of either actual packet splits fully in the relevant cyclotomic field at 59². This assertion excludes nonsplit support globally, not just up to the size of a scan. At 83² we do not assert an upper exclusion at order two.
* Exact above-degree order-two test when wanted: if p≡−1 mod q², the trace completion `P` of #673 reduces reciprocal singularity to the simultaneous same-root zero of P,P',B, where B is the upper trace polynomial. Common rational resultant divisors are tested only in the specified class. A separate lower test computes S=A(x)+A(x⁻¹) and U=(A(x)−A(x⁻¹))/(x−x⁻¹) in the lower trace coordinate, using original coefficients, so it also applies below the degree. There is no assertion that all common rational resultant divisors are real collisions. q=23 has direct upper trace norm gcd one, independent of a quadratic content certificate.
* At **41² and 59²**, the actual positive lower and upper norms are coprime and **both residual parts after stripping all primes up to the **square of the degree** remain nonsquare**. This proves two distinct private primes of odd **full** discriminant valuation above the square of the degree at each of these strict-Q3 degrees, not merely a local unit or a packet parity. Their existence here does not require factoring either integer. The exact projected upper norm is checked mod four primes by the full finite-field resultant, and the lower norm is checked by an ordinary exact cyclotomic resultant. The normalized small split-jump witnesses 83 and 827 independently give valuation one below degree at the two cases. Divided lower products modulo these primes are respectively 54 and 620. Neither of these is one of the claimed above-degree primes. The exact cutoffs are 2,825,761 and 12,117,361, and the only odd-valuation primes at or below these respective cutoffs are 83 and 827. The squared-cutoff runs took about 9 and 72 seconds with concurrent work; the latter peaked at 1,471,992 KiB. The large odd-period run at q=83 took 266.5 seconds under concurrency; degree-118 q=59 took 34.0 seconds.

## Reproduction

```sh
python3 Yamamura/Research/check_cyclic_period_ideal.py
python3 Yamamura/Research/check_cyclic_period_ideal.py 11 47 59 83
python3 Yamamura/Research/check_cyclic_period_ideal.py --odd 23 47 59 83
python3 Yamamura/Research/check_cyclic_period_ideal.py --lower 59 83
python3 Yamamura/Research/check_trace_inert_ideal.py
python3 Yamamura/Research/check_trace_inert_ideal.py --lower 59 83
curl -fsSL https://raw.githubusercontent.com/porarrirr/yamamura-conjecture/df520e9e4c0fca81599bc5fb234bbeafe839c82e/Yamamura/Research/check_primitive_top_content.py -o /tmp/yamamura_671_top.py
python3 Yamamura/Research/check_coprime_prime_square_packets.py --top-checker /tmp/yamamura_671_top.py --squared-cutoff 41 59
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The dependency on the #671 top projection is pinned by both its source commit and verified Git blob; all cross-packet and smooth-stripping conclusions are separate. Python 3.12.16/FLINT 0.9.0/SymPy 1.14.0. Arithmetic includes 880 independent literal period products/traces, 225 literal moments, 26 controlled split synchronized ideals and 26 matching positive index controls, the odd subgroup generator/modular comparisons, and 22 inverse-Frobenius trace checks. Lean checks the column span, Bézout padding, Gram minor, residue-degree multiplication and anchor arithmetic. Eight tests and Lean/Mathlib 4.36 ordinary verifier PASS (4,198 jobs and both kernel replays). Cyclotomic identifications and the high-bit computations remain prose and executable checks, not a Lean endpoint.

**First remaining goal:** at each prescribed strict-Q3 degree force an odd private valuation or a nonsquare full unit without computing its full norm. In the order approach the fully split cross-label sector remains, and arbitrary q−1 can have more small odd divisors; the explicit q results give no universal prime existence theorem.
