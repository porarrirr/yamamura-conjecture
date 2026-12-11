# Additive four-root cuts beyond one finite-log Möbius orbit

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), [#615](https://github.com/porarrirr/yamamura-conjecture/pull/615), [#616](https://github.com/porarrirr/yamamura-conjecture/pull/616), [#253](https://github.com/porarrirr/yamamura-conjecture/pull/253), and [the pinned #471 audit](https://github.com/porarrirr/yamamura-conjecture/blob/e988a0a99983543e501eece162eb1aaa6a94a6e5/research/failures/diagonal-signed-pair-local-square.md). Role: mathematical research, target/exploration. This treats some pairs *not* in one orbit under \(x\mapsto1-x,x^{-1}\), without assuming they arise by any involution. It does not assert that every collision has the requisite relation.

## Claims

For odd \(n>1\) write \(\mu_n=\{x:x^n=1\}\) over an algebraic closure of \(\mathbb F_p\), with \(p\) odd. A proper relation is \(a+b=c+d\) with different *unordered pairs*, allowing a pair to have a repeated term.

1. If a power of Frobenius is equal, on \(\mu_n\), to the positive even power \(g\ge2\) or the negative power \(-g\) with \(g\ge2\), a proper relation requires \(p\mid C\), for a nonzero effectively constructible integer depending only on the signed exponent. This is an all-gap pointwise obstruction (e.g. \(p=n+g\)), with no size bound on the general certificate asserted. The inversion and squaring actions separately give an outright exclusion.
2. **For every odd square \(n>1\) and prime \(p=n+g\), \(g=2,4,6\), \(\mu_n\) has no proper additive relation.** This is unbounded in the degree. For \(g=4\), the only possible primes at arbitrary odd degree are 19 and 89, and \(p=19,n=15\) really does admit the relation. For \(g=6\), exact integer obstructions leave just one odd-square case, \(n=25,p=31\); an independent relative degree-five argument excludes it.
3. If \(q\mid n\) is prime, \(p\nmid n\), and \(\operatorname{ord}_n(p)=q\operatorname{ord}_{n/q}(p)\), every proper relation is wholly contained in one coset of \(\mu_{n/q}\). This gives an exact relative additive energy recurrence and does not require a small gap.

**Connection and limitation.** Let \(x,y\in\mu_n\setminus\{1\}\) be distinct and not reciprocal, and put \(w=(1-y)/(1-x)\). If \(w\in\mu_n\), then \(1+xw=y+w\); if \(w=-z\) with \(z\in\mu_n\), then \(1+z=y+xz\). Each is proper: the first can be trivial only if \(y=1\) or \(w=1\); the second only if \(y=1\) or \(y=z=x^{-1}\). Thus the theorem excludes this signed chord-ratio configuration, in particular simultaneous stationary roots of that type. It can apply to a pair in genuinely different Möbius orbits: \((p,n,x,y,w)=(43,21,4,6,16)\) is an exact control of such a relation, not asserted stationary. The actual strict-Q3 counterexample to **universal applicability** in Section 6 matters: two valuation-one stationary roots can have \(w^n\ne\pm1\). Consequently there is no complete noncancellation or nonsquare claim here.

## 1. Normalized pair products

Suppose \(a+b=c+d=s\) is a proper relation. The common sum is not zero, since \(-1\notin\mu_n\). Normalize the two pairs by \(s\), and use \(u=ab/s^2,\ v=cd/s^2\). Both are nonzero and \(u\ne v\), by equality of the monic quadratic if the products agree. Write
\[
 D_0(T)=2,\quad D_1(T)=1,\quad D_{j+2}(T)=D_{j+1}(T)-T D_j(T).
\]
For a normalized pair \((A,B)\), \(D_j(AB)=A^j+B^j\).

Let \(p^\ell\equiv m\bmod n\), \(m=\pm g\). At positive exponent \(m=g\) put \(L_m(T)=D_g(T)\); at negative exponent \(m=-g\) put \(L_m(T)=D_g(T)/T^g\). Frobenius of the sum forces \(L_m(u)=L_m(v)\ne0\) and two iterations force \(D_{g^2}(u)=D_{g^2}(v)\). Also
\[
    u^{p^\ell}=\phi(u),\quad v^{p^\ell}=\phi(v),
    \qquad \phi(T)=T^g/D_g(T)^2.
\]
The same rational formula works for the negative exponent because both the raw product and the square of the sum rescale by \(T^{-2g}\) in the appropriate quotient. If \(m=-1\), equality of the inverse sums implies \(s/(ab)=s/(cd)\) immediately, so the pairs were equal. If \(m=2\), equality of the ordinary and squared sums similarly forces equality of products in odd characteristic.

## 2. A finite-pair and Galois-component certificate

We first show that over \(\mathbb C\) the off-diagonal pairs satisfying the two moment equations, with \(uvD_g(u)D_g(v)\ne0\), form a finite set \(\mathcal S\). The underlying elementary degree fact is that for a nonconstant rational function \(A(T)/B(T)\) in lowest terms the index of its generated subfield in \(\mathbb C(T)\) is \(\max(\deg A,\deg B)\): the pencil \(A(X)-YB(X)\) is irreducible since it is linear in \(Y\) and the coefficients are coprime. Equivalently the degree is the total order of the poles.

* For \(m=g=2k\), \(F=D_g\) has degree \(k\). The leading coefficients of \(D_{2k}\) are \(2(-1)^k\) and \((-1)^{k-1}k^2\), by the recurrence (the odd-index leading coefficient in between is \((-1)^k(2k+1)\)). Subtract the leading multiple of \(F^g\) from \(D_{g^2}\). The next coefficients do not cancel: their ratios to the canceled leading terms are \(-(gk)^2/2\) and \(-gk^2/2\). The resulting polynomial has degree \(gk-1\), coprime to \(k\).
* For \(m=-g\), \(L_m\) has only a pole at zero, of order \(g\). The rational function \((D_{g^2}-1)L_m^g\) has there a pole of order \(g^2-1\): \(D_{g^2}'(0)=-g^2\). It has no other pole, since \(L_m\) decays at infinity to order at least \(g/2\), while \(\deg D_{g^2}\le g^2/2\). These two function degrees are again coprime.

In either case the field generated by the two moment functions has index dividing two coprime degrees, hence is all of \(\mathbb C(T)\). Therefore \(T\) is a rational function of its two moments. Outside finitely many \(T\) where that inverse denominator vanishes, the moment pair uniquely determines \(T\). For each remaining \(T\), only finitely many other points can have the same first moment since it is nonconstant. The equations and saturation have rational coefficients, so the finite solutions are algebraic and stable under conjugation over \(\mathbb Q\).

If some entire Galois orbit in \(\mathcal S\) were carried into itself by \((u,v)\mapsto(\phi(u),\phi(v))\), take normalized ordered roots \((A,B,C,D)\) with pair sums 1 and products \(u,v\). Applying the signed power \(m\) to each coordinate and dividing by the common sum \(L_m(u)\) produces another normalized quadruple, with products \(\phi(u),\phi(v)\). The sequence of normalized quadruples is finite (at most four ordered choices for each candidate pair). Repetition forces every ratio of two coordinates of the starting quadruple to be a root of unity: ratios are iterated by the signed power \(m\) whose absolute value is at least two. Thus all four complex numbers lie on one centered circle. A fixed nonzero midpoint determines its unordered chord endpoints on a circle, including the tangent/repeated case. The two sums are 1, so the pairs agree, contradiction to \(u\ne v\).

Here is a finite certificate construction, including reduction at bad primes. Choose an integer \(b\) such that \(z=u+bv\) separates distinct points of \(\mathcal S\cup\phi(\mathcal S)\); only finitely many \(b\) are forbidden. Interpolate \(u=U(z),v=V(z)\) on \(\mathcal S\); the polynomials have rational coefficients by uniqueness and Galois symmetry. The \(z\)-coordinates have a rational squarefree polynomial with irreducible factors \(f_i\) for the distinct Galois orbits. Take the diagonal resultants of \(f_i(z)\) against the polynomial obtained by clearing denominators in
\[
             f_i\big(\phi(U(z))+b\phi(V(z))\big).
\]
Each is nonzero by the orbit argument: a common root would imply that the image is in the same orbit, by separation on the union, and then all conjugates map into it. Saturate the original moment equations by the forbidden expressions \(uv(u-v)D_g(u)D_g(v)\), using an auxiliary inverse variable. To account for reduction, the identities on the finite set (the \(z\)-polynomial and the interpolation identities) lie in the radical ideal. Express a suitable power of each as a rational polynomial combination of the saturated equations; this is effective by Gröbner algorithms or increasing-degree rational linear systems and the Nullstellensatz. Clear the finitely many denominators in these identities, the interpolation and the chosen resultants into one nonzero integer. If \(\mathcal S\) is empty, the same construction is just a certificate for 1 in the ideal. At primes not dividing the extra integer the identities hold for every actual point; Frobenius makes the *same* \(f_i\) vanish on its image \(z^{p^\ell}\). Thus it divides the corresponding diagonal resultant. Multiplying the denominators and nonzero resultants gives the stated support integer. This argument does **not** replace characteristic-zero optimal bounds with an unproved uniform height bound.

## 3. Small exact gaps without generic elimination

For \(g=4\), \(D_4(T)=1-4T+2T^2\) and unequal products \(u,v\) force \(u+v=2\). Put \(k=uv\); their common \(D_4=1-2k\). The Frobenius image again has \(u^p+v^p=2\), so
\[
 2(1-2k)^2=u^4+v^4=16-16k+2k^2
 \quad\Longrightarrow\quad(k-1)(3k+7)=0.
\]
The case \(k=1\) would make \(u=v=1\); thus \(k=-7/3\). Since \(k\) is rational in the prime field and nonzero, the product of the two Frobenius equations gives \(k^3=(1-2k)^4\), whence \(p\mid 84550=2\cdot5^2\cdot19\cdot89\). For \(p=n+4\) and odd \(n>1\), only \(n=15\) or 85 can remain, neither square. Over \(\mathbb F_{19^2}\) the roots of \(X^2-2X+7\) are genuine nontrivial 15th roots and sum to \(1+1\), a proper relation.

For \(g=6\), \(D_6=1-6T+9T^2-2T^3\). Unequal products give \(P=uv=S^2-9S/2+3,\ S=u+v\); their common trace is \(F=1+(2S-9)P\). Write \(W=u^6+v^6\), calculated by the pair recurrence with sum \(S\) and product \(P\). Then \(S^p=W/F^2,\ P^p=P^6/F^4\). Substituting the image back into \(P=S^2-9S/2+3\) gives
\[
      2W^2-9WF^2+6F^4-2P^6=0.
\]
Over \(\mathbb Q\) this is \((3/32)(S^2-6S+4)f(S)\), with explicit degree-ten integer \(f\) (computed by the displayed formula), leading coefficient 320. The quadratic factor is proportional to \((u-v)^2=S^2-4P\), so it cannot vanish here at \(p>6\). The first two iterates of \(S\mapsto W/F^2\), evaluated via homogeneous substitutions with denominators nonzero at a candidate, must both satisfy the same \(f\) modulo \(p\).

The first diagonal resultant has 1,556 bits. Strip 2,3,5; the residual modulus has 1,271 bits, and the next iterate is computed in its monic degree-ten quotient using the inverse of 320. Taking the gcd of the two resultant obstructions leaves only
\[
       7,\ 11,\ 31,\ 41,\ 71,\ 79,\ 181,\ 251,\ 6761,\ 55126494767 .
\]
The checker verifies the full factor product and trial primality, so no unfactored support is assumed away. Filtering \(n=p-6>1\) for odd squares leaves \(p=31,n=25\) only. The last section below excludes it by a separate field-degree check; it is in strict Q3. Two resultant masks can admit a prime via different roots, but all reasoning here uses their gcd only as an **upper** candidate set.

## 4. A complementary extension-degree cut and exact energy

Let \(q\mid n\) be prime with the relative order jump stated above. A primitive \(\zeta_n\) generates a degree-\(q\) extension of the field \(K\) containing \(\zeta_n^q\), and its first \(q\) powers form a \(K\)-basis. Each \(n\)-th root lies in one of the disjoint axes \(\zeta_n^i\mu_{n/q}\) in this basis. If two summands lie in different axes, the coordinates determine them uniquely, up to order. If both lie in one axis, their sum is not zero (odd torsion in odd characteristic), and the other two summands must lie in that same axis. Hence proper collisions descend after common rescaling. For the number \(E_n\) of ordered additive collisions, this gives
\[
      E_n=qE_{n/q}+2q(q-1)(n/q)^2.
\]
In particular a chain of full relative order jumps preserves the absence of proper collisions, not just the exclusion of full harmonic fibers.

For \(p=31,n=25\), \(\operatorname{ord}_{25}(31)=5,\ \operatorname{ord}_5(31)=1\). The five small roots are \(1,2,4,8,16\) mod 31, whose fifteen unordered sums, repetitions allowed, are all distinct. The basis argument excludes the single square survivor at gap six. An independent finite-field implementation checks all 325 unordered pair sums in \(\mathbb F_{31}[X]/(X^5-2)\).

## 5. Reproduction

Lean checks the unordered-root recovery, nonzero sum of odd torsion, the normalized quartic expression and cleared Frobenius law, the universal gap-two cut, the gap-four characteristic identity, the gap-six product relation and the exact square/finite-field arithmetic anchors and the signed ratio Euler residue. The all-gap field-degree and resultant constructions and the norm-to-witness interpretation are written mathematics, not a Lean endpoint. Lean/Mathlib 4.36 ordinary verifier: 4,204 jobs, all three kernel replays and import/axiom audit; eight tests passed; core 7 direct/2,833 transitive imports, anchor 3/3,299.

Run:
* python3 Yamamura/Research/check_additive_four_root_cut.py
* g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/check_signed_chord_obstruction.cpp -o /tmp/signed-chord && /tmp/signed-chord
* python3 -m unittest discover -s tests
* python3 scripts/verify.py

The independent Python 3.12.16 / SymPy 1.14.0 certificate takes about 0.2 s and 46,900 KiB, including 676 direct split pair-sum controls. The independent GCC 14.2 C++ calculation takes about 1.31 s/200,576 KiB and evaluates only the two already identified stationary residues, using a linear modular inverse table and Newton lifts, not a full-degree resultant or a new degree sweep.

## 6. A genuine failure of the global signed-ratio hypothesis

At the actual strict-Q3 degree \(n=7137^2=50,936,769\) and above-degree prime \(p=67,915,693\), the two previously certified stationary residues are \(x=41678604,\ y=30971853\). Independent exact evaluation gives their critical values modulo \(p^2\) as \(p\cdot43337472,\ p\cdot23607830\), so both are valuation-one contributions. The pinned #471 computation certifies that there are no other stationary roots and that the total angular unit is square. Here \(w=(1-y)/(1-x)=33229713\) and \(w^n=21096478\notin\{1,-1\}\pmod p\). Thus a real Q3 cancellation need not satisfy the signed-ratio hypothesis, which cannot be used as a universal assumption. The counterexample concerns this route, not Yamamura (the same degree has a different local witness).

**First residual goal:** an additional algebraic relation independent of the signed chord ratio that handles actual unrelated cancelling roots, or a mechanism selecting some different prime at each prescribed odd-square degree.

## Lean verification status

`Yamamura.Research.AdditiveFourRootCut` and `.AdditiveFourRootCutAnchor` compile under Lean 4.36 and are kernel-checked: pair sum/product uniqueness, odd-torsion nonvanishing, normalized quartic algebra, gap-two/gap-four/gap-six cuts, and the exact order jump with fifteen distinct pair sums of the n=25 anchor. Registered as graph nodes `additive-four-root-cut-input` and `additive-four-root-cut-anchor-input`. The general Galois/resultant proof and finite-gap enumeration remain unformalized.
