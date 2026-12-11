# The Gaussian inverse-sign lattice gives square-root-period gaps

Refs #1, #581, #584, #606, #607. No target or active-route change.

Let \(W(T)=(\log T/\log\log T)^{11}\). Fix any integer root progression admitting odd roots, and any finite set \(\mathcal S\) of rational primes. **Every sufficiently large root interval starting at \(T\) of length \(O_{\mathcal S,\mathrm{step}}(\sqrt{W(T)})\)** contains a composite odd root in that progression whose square degree has a genuine odd discriminant valuation at some rational prime outside \(\mathcal S\). The statement applies within strict Q3 whenever the interval fits, giving the same upper bound on gaps between certified composite roots in each sufficiently large Q3 block. The old full-cycle existence argument costs \(O(W(T))\). No prime-root short-window theorem or proof at an arbitrary prescribed root is claimed.

## A uniform square-root gap for a single Gaussian detector

Let \(p\equiv3\bmod8\) be a Gaussian detector from #581, so that \(d=\operatorname{ord}_p(-2)>1\) divides \((p-1)/2\), all its prime factors are \(1\bmod4\), and one can choose \(i^2=-1\bmod d\). Assume \(p\nmid M\) and \(\gcd(M,d)=1\) for a fixed even progression step \(M\), with odd \(r\bmod M\).

For \(p\nmid s\) and band \(2p^e\le s^2<3p^e\), the full normalized discriminant is a nonzero square times \((1-(-2)^{s^2})/3\) mod \(p\), unless this last expression is zero (#581/#606). When \(t\equiv i s\bmod d\), these expressions at \(s,t\) are either both zero or have opposite quadratic characters: multiplication by a square root of \(-1\) inverts the odd-order power of \(-2\), and inversion contributes a factor \(-1\) times a square. The simultaneous zero condition is \(\rho(d)\mid s\) with \(\rho(d)=\prod_{\ell^k\parallel d}\ell^{\lceil k/2\rceil}\).

Consider the lattice \(\Lambda=\{(u,v)\in\mathbb Z^2:v\equiv iu\bmod d\}\). It has index \(d\), and is invariant under \((u,v)\mapsto(-v,u)\), since \(i^2=-1\bmod d\). Thus it is an ideal of \(\mathbb Z[\sqrt{-1}]\). The Euclidean algorithm for the Gaussian norm (divide, round both coordinates within \(1/2\)) gives a generator \(a+b\sqrt{-1}\). The lattice basis is \((a,b),(-b,a)\), and its determinant gives \(a^2+b^2=d\). Because the lattice contains a vector of first coordinate 1, \(\gcd(a,b)=1\). Both \(a,b\) are nonzero: otherwise the gcd condition would force determinant 1.

The points satisfying also \(s=t=r\bmod M\) form a nonempty coset of \(M\Lambda\), by coprimality. This coset has covering radius \(M\sqrt{d/2}\): express the desired point in the two orthogonal basis coordinates and round each coefficient to the nearest integer. Let \(w\) be one of the two basis vectors of \(M\Lambda\) whose first coordinate is not \(0\bmod\rho(d)\), which exists by coprimality and \(\gcd(a,b)=1\). Let \(C\) be the center of a proposed real interval \([T,T+5M\sqrt d]\). Choose one coset point within \(M\sqrt{d/2}\) of \((C,C)-w/2\) and add \(j w\) for \(j=-1,0,1,2\). All four pairs lie in the square window: the coordinate error is bounded by \((1/\sqrt2+3/2)M\sqrt d < (5/2)M\sqrt d\).

At most one of these four pairs is singular. Indeed the zero-period progression in the \(j\) variable has modulus \(\rho(d)/\gcd(\rho(d),w_1)>1\) with prime factors at least 5. At most one pair has \(p\mid s\) and at most one has \(p\mid t\): both coordinates of \(w\) are nonzero mod \(p\), since \(p\nmid M\) and \(0<|a|,|b|\le\sqrt d<p\). Hence some pair is regular and unramified, and one of its two roots has negative full local sign. This proof needs neither a complete order cycle nor equidistribution of the signs on a short interval.

The square-root scale is necessary up to constants for the **inverse-pair strategy alone**. Modulo \(d\), for every signed difference \(\delta=t-s\) with \(|\delta|\le L\) there is at most one residue of \(s\), since \(\gcd(i-1,d)=1\) (a common prime would divide 2). That residue can enter at most \(L+1\) integer intervals \([T,T+L]\) modulo \(d\). So if \((2L+1)(L+1)<d\), some starts admit no inverse pair even without imposing parity or clearing singular roots. This does not lower-bound the actual gaps between negative signs; another mechanism may do better.

## Uniform Band-2 selection and excluded primes

Refine the given progression to odd roots and, if necessary, add a congruence that forces divisibility by a fixed odd prime coprime to the given step. The refined progression has a fixed even step \(M\) and all sufficiently large roots there are composite.

Apply the fixed-modulus short-interval Gaussian pool from #584 §1 with \(K\) containing the odd prime factors of \(M\) and the odd primes of \(\mathcal S\), requiring \(p\equiv-1\bmod K\). This is the previously derived fixed-progression modification of [Matomäki's short-interval sieve](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Primesm2n2p1.pdf), not a growing-modulus statement. The Band-2 pocket of #584 §4 supplies \(\gg_K W(T)^{10/11}/(\log W(T))^{3/2}\) such \(p\asymp W(T)\), all valid across \([T,21T/20]\). Then \(\gcd(M,d)=1\), and \(p\nmid M\) automatically for large \(T\). The lemma applies uniformly, since \(d\le p\) and the new window has length \(O_M(\sqrt{W(T)})\). For sufficiently large \(T\) the window is inside \([T,21T/20]\).

For the certifying root \(s\), the positive integer \(J=\operatorname{Res}(S_{s^2},L_{s^2} F_{s^2})\), \(L_{s^2}=\operatorname{lcm}(1,\ldots,s^2)\), is in the rational squareclass of the discriminant. It is odd by the single-monomial leading reduction at 2, as in #584. The certifying detector gives \((J/p)=-1\), while every odd \(\ell\in\mathcal S\) satisfies \((\ell/p)=1\) by quadratic reciprocity and the imposed congruence. Consequently an actual odd valuation of the discriminant occurs outside \(\mathcal S\).

Every member of the detector pool gives at least one negative root in this common \(O_M(\sqrt W)\) window. Pigeonholing yields a composite root with \(\gg_{K,M} W^{9/22}/(\log W)^{3/2}\) **distinct local nonsquare detectors**. These are not necessarily distinct odd-valuation primes of the discriminant.

## Evidence and limits

The replay constructs the Gaussian bases and rounds with exact integers. It checks 7,917 progression windows for 174 detector primes (including non-prime orders and actual singular/ramified discards), 221 actual strict-Q3 windows, and six dense independently normalized original-resultant comparisons. One certified interval starts at 117772, has length 930 less than order 953, and gives the composite root 117993 at \(p=1907\), with full normalized angular unit 1241 up to the square factor. For the inverse-pair barrier, at period 953 it independently finds 512 starts without an inverse pair at length 20. The Lean module checks orthogonal scaling, the rounding-error arithmetic, four-slot avoidance, and the band/progression anchor. The Gaussian ideal, sieve and discriminant links are prose, not a formal endpoint.

    python3 Yamamura/Research/check_gaussian_square_root_gap.py
    python3 scripts/verify.py

Next obligation: an actual witness at a prescribed \(s\), rather than inside a shrinking relative neighborhood. Multi-detector counts or a better covering constant alone cannot remove the inverse-pair obstruction.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.GaussianSquareRootGap` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.GaussianSquareRootGap` compiles under Lean 4.36 and is kernel-checked: orthogonal lattice-distance arithmetic, squared-error bounds, four-slot avoidance `survivesThree`, and the explicit anchor behind the square-root-period witness gap. Registered as graph node `gaussian-square-root-gap-input`. The lattice/sieve/discriminant linkage remain unformalized.
