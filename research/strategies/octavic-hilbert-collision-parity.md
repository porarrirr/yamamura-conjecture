# Octic Hilbert parity separates two compensating prime requirements

Refs #1, #693, #706–#708, #717–#720, #722. This is a global necessary condition, not a new unconditional discriminant witness. It is a different projection of the translated Hilbert equations: it retains an augmentation coefficient that equals a branch valuation bit with **no angular units left** under the square hypothesis.

Let \(n=q^{2a}\) be strict Q3 with \(q\equiv1\bmod8\) an odd prime, \(a\ge1\), \(L=\operatorname{lcm}(1,\dots,n)\), \(A=LF_n\), and \(W=\prod_{j=1}^{2a}N_{K_j/\mathbb Q}(A(\zeta_{q^j}))\) for \(K_j=\mathbb Q(\zeta_{q^j})\). Let \(E/\mathbb Q\) be the unique degree-eight subfield at conductor \(q\), write \(\sigma\) for a generator of its cyclic group, and form
\[
D=\prod_j N_{K_j/E}(A(\zeta_{q^j})),\qquad N_{E/\mathbb Q}D=W.
\]
The quadratic descent \(D_2=N_{E/E_2}D\) with \(E_2=\mathbb Q(\sqrt q)\) is the direct orientation of #717/#719.

**Theorem.** If \(W\) is a rational square, then the number of odd rational primes \(p\equiv3\bmod4\) split completely in \(E\), at which both quadratic branches of \(D_2\) have odd valuation, is even. In particular this is not an assertion that every collision with locally square \(W\) has zero local projected word.

## Proof of the projected reciprocity law

For each rational place \(p\) and shift \(k\in\{0,\ldots,7\}\), let \(b_p(k)\in\mathbf F_2\) be the sum of the bits of \((D,\sigma^k D)_v\) over the places of \(E\) over \(p\). Global Hilbert reciprocity gives \(\sum_p b_p(k)=0\) for each \(k\). Regard this as the sum of the words \(B_p(X)=\sum_k b_p(k)X^k\) in \(\mathbf F_2[X]/(X^8-1)\). The coefficient of \(t^2\) at \(X=1+t\) is the sum of slots \(2,3,6,7\).

- **Odd nonsplit places.** For \(p\ne q\), if the residue degree in \(E\) is \(f>1\), then the tame coefficient and unit character of \(\sigma^kD\) at any fixed place are periodic in \(k\) with period \(8/f\). This is because \(\sigma^{8/f}\) lies in the decomposition group, whose local automorphisms preserve valuations and residue-field quadratic characters. The word repeats with period dividing 4 and its selected slots cancel. At \(q\), the extension is totally ramified, the same tame invariance gives period 1, and its coefficient also vanishes.
- **Dyadic places.** Set \(M=2^{\lfloor\log_2 n\rfloor}\). In every dyadic cyclotomic factor and for a primitive root \(z\),
  \[
  MF_n(z)/z^M\equiv 1+2(z^{-M/2}+z^{M/2})\pmod4.
  \]
  The norm of \(z^M\) down to \(E\) is 1: a subgroup unit \(u\not\equiv1\bmod q\) permutes the exponents, so their sum is zero modulo \(q^j\). Such a unit exists as \(q-1>8\). The factors \(L/M\) are odd scalars. Thus \(D\) is a unit, congruent to 1 modulo 2, and its mod-4 profile is invariant under complex conjugation. For units \(1+2a,1+2b\) in an unramified dyadic field the Hilbert bit is the absolute residue trace of \(\bar a\bar b\); it depends only on the mod-4 profiles. If conjugation is nontrivial in \(E\), it either exchanges dyadic places, which cancel in pairs, or fixes a place and puts the two reduced profiles in the fixed subfield of index 2, so the absolute trace vanishes. If conjugation is trivial in \(E\), the terms \(z^{-M/2}+z^{M/2}\) cancel in pairs in the mod-2 relative trace from \(K_j\). The profile then reduces to a common rational scalar, whose bits sum to zero because the total degree is 8. Hence \(B_2=0\).
- **Real places.** All are complex if conjugation is nontrivial in \(E\). Otherwise \(D\) and its conjugates are positive real products of complex conjugate factors. Thus the infinite-place contribution vanishes.
- **Odd split places.** Let \(e_i,u_i\in\mathbf F_2\) be the valuation parity and the angular quadratic bit of \(D\) at the \(i\)th place in cyclic order, and \(\delta_p\) the bit of \((-1/p)\). With \(e(X)=\sum_i e_iX^i\) and \(u(X)=\sum_i u_i X^i\), the tame formula is
  \[
  B_p(X)=\delta_p e(X)e(X^{-1})+e(X)u(X^{-1})+u(X)e(X^{-1}).
  \]
  Since \(W=N(D)\) is locally square, both \(e(1)\) and \(u(1)\) are zero. Substituting \(X=1+t\) (or \(X^{-1}=1+t+t^2\bmod t^3\)) makes the two angular terms have equal second coefficients, which cancel. The second coefficient is exactly \(\delta_p [t]e(1+t)=\delta_p\sum_{i\ {\rm odd}}e_i\). The last sum is parity of one quadratic branch of the norm \(D_2\), and the other has the same parity.
   
Summing the coefficient proves the theorem. This uses actual critical values only in the dyadic vanishing; it is not a claim about arbitrary tuples of synthetic odd-site data.

## Combining distinct necessary conditions at \(953^2\)

In the upper half of Q3 where the #722 square-root \(2\)-character is positive, #717/#722 force an odd prime \(B\equiv3,5\bmod8\) with quadratic depths whose difference is \(2\bmod4\). The octic law separately forces another prime of type \(C\) if the count of known \(p\equiv3\bmod4\) completely split primes with both quadratic depths odd is odd.

At \(q=953\), the sole below-degree eligible contact for either condition is \(p_0=1907\), with depths \((1,1)\) and opposite quadratic labels. For \(C\), \(p\equiv3\bmod4\) and \(\operatorname{ord}_{q}(p)\mid119\); for \(B\), \(p\equiv3,5\bmod8\) and \(\operatorname{ord}_{q}(p)\mid238\) by #722. For the below-degree pass let \(P\) be the largest \(p\)-power at most \(n\) and \(b=\lfloor n/P\rfloor\). The normalized residue numerator is a nonzero scalar times the \(P\)-th power of \(H_b(X)=\sum_{i=1}^bX^i/i\). The roots in the two candidate conductors have degree at least \(\operatorname{ord}_{q}(p)\); discard if this exceeds \(b-1\), the degree of \(H_b/X\), and otherwise take the exact polynomial gcd with the nonidentity \(n\)-torsion. There are 129 eligible \(C\) tests and 215 \(B\) tests, with the only contact \(1907\); independently the two roots' lifted digits are \(551,404\) and their relative exponent 21 is a nonsquare modulo 953. Thus \(p_0\) contributes one to the octic parity and none to the imbalance requirement.

**At least two distinct primes above \(n\) must divide \(W\) under the square hypothesis.** The parity law and #722 require \(C,B>n\). If they differ, this is immediate. If they coincide, the quadratic depths \(a,b\) there are both odd (condition \(C\)) but differ by \(2\bmod4\) (condition \(B\)); hence \((a+b)/2\) is even. That prime then contributes \(+1\) to \((2/\sqrt W)\). The anchor \(1907\) contributes \(-1\), whereas the dyadic calculation gives \((2/\sqrt W)=+1\) for \(953^2\). So there must be a different prime \(R\ne B,p_0\) with \((2/R)=-1\) and \(v_R(W)/2\) odd. This forces \(\operatorname{ord}_q(R)\mid238\), since order divisible by 4 makes every individual norm valuation a multiple of 4. The same 215 gcds then give \(R>n\). There is no claim that \(R\) must itself be a collision, that any of these primes are newly identified, or that the global square hypothesis follows from the old signs alone. The known \(19\)-adic nonsquare at this degree is separate (#717).

## Infinitely many actual exponents retain the anchor

The two-extra-prime conclusion without the above-degree threshold holds on an infinite set of actual \(n=q^{2a}\), still in sub-band 27. Put \(q=953,\ p_0=1907,\ n_0=q^2\), \(P=p_0^e\) the largest \(p_0\)-power at most \(n\). Take simultaneously close returns of \(2(a-1)\log_{p_0}(q)\) and \(2(a-1)\log_2(q)\), modulo 1, to zero. There are unbounded such \(a\) by the pigeonhole recurrence on the two-dimensional torus (including if one or both coordinates are rational). The initial values are strictly inside the relevant bands, so one can require \(h=27\), \(b=476\), and \(\lfloor p_0n/P\rfloor\in\{n_0-1,n_0\}\). Here \(e\ge2\) eventually; returning from either side is allowed.

There are no \(q^j\), \(j\ge2\), contacts at \(p_0\): their residue degrees are at least \(q\), since \(p_0=1+2q\) and does not lift to 1 modulo \(q^2\), whereas \(H_{476}/X\) has degree 475. On the two order-\(q\) roots, the mod-\(p_0^2\) value of \(P F_n(z)\) only keeps indices \(i=p_0^{e-1}r\); their count is the stated cutoff and their term is \(p_0z^r/r\) after reduction because \(z^{p_0^{e-1}}=z\). The constant term \(P\) vanishes instead of contributing \(p_0\). If the cutoff is \(n_0-1\), the missing term contributes the additional divided correction \(-n_0^{-1}\equiv-4\bmod p_0\), as \(z^{n_0}=1\). The two surviving digits are therefore \((550,403)\) or \((546,399)\), all nonzero. The branch depth pair \((1,1)\) at \(1907\) persists (the factor \(L/P\) is a unit). Thus the octic parity and the same square-root/imbalance argument require at least two **other** odd rational primes in each such degree, under the square hypothesis. This infinite consequence does not put either prime above the varying \(n\).

Remaining: use actual sparse split critical values to eliminate the remaining two-site or larger above-degree support, or find an independent surviving odd valuation/nonsquare unit. The parity law does not do this by itself. Lean checks the augmentation algebra and half-depth congruences, not class-field and reciprocity linkage. Replay the companion Python script and the ordinary verifier. The recurrence proof is written, not formalized.
