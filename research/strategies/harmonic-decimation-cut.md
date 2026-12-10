# Exact decimation at a nonsplit prime-power conductor

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7578763981)), #254, #340, #536 and #537. The relative coefficient-content strategy is not new. The new arithmetic step identifies a particular coordinate as a shorter actual harmonic sum, and tests the resulting obstruction against the unfactored actual upper cofactor.

## A necessary condition at a smaller degree

Put \(D_m=\operatorname{lcm}(1,\ldots,m)\), \(F_n(X)=1+\sum_{k=1}^n X^k/k\), and \(R_d(n)=\operatorname{Res}(\Phi_d,D_nF_n)\). Let \(\ell\) be an odd prime, \(p>n\) prime, \(\ell^j\mid n\), and \(1\le a=v_\ell(p-1)<j\). Define \(t=\ell^{j-a}\), \(m=n/t\), and
\[
S_{a,j}(n)=\operatorname{Res}\!\left(\Phi_{\ell^a},D_m\left(t+\sum_{k=1}^{m}\frac{Y^k}{k}\right)\right).
\]
Then \(p\mid R_{\ell^j}(n)\) implies \(p\mid S_{a,j}(n)\).

Indeed, \(D_n,D_m,t\) are units at \(p\). If \(z\) is a primitive \(\ell^j\)-th root annihilating \(F_n\) in characteristic \(p\), then \(y=z^t\) has order \(\ell^a\) and lies in \(\mathbb F_p\). It cannot be an \(\ell\)-th power there: raising such a power to \((p-1)/\ell\) would give 1, whereas that exponent is not divisible by \(\ell^a\). The odd prime-power binomial criterion makes \(X^t-y\) irreducible, so \(1,z,\ldots,z^{t-1}\) is a power basis. The coefficient at 1 of \(F_n(z)\) is
\[
1+\sum_{k=1}^{m}\frac{y^k}{tk}
  =t^{-1}\left(t+\sum_{k=1}^m y^k/k\right).
\]
It must be zero. The shorter resultant records that implication. This is a vanishing condition, not a valuation formula, and neither the converse nor a similar claim for \(p\le n\) is assumed. When \(a\ge j\), the prime is already fully split and there is no shortening.

For any cofactor \(U\) of an actual norm, \(\gcd(U,S_{a,j}(n))=1\) rules out all joint primes in the corresponding nonsplit stratum at once; it does not require factoring \(U\), choosing a single Frobenius root, or constructing \(R_{\ell^j}(n)\). The special case \(a=j\) is the original norm and tests the remaining split stratum with no decimation.

The same shortening applies to mixed conductors \(\ell^j c\mid n\), with \(\gcd(\ell,c)=1\). Set \(f=\operatorname{ord}_c(p)\) (take \(f=1\) for \(c=1\)) and use \(K=\mathbb F_{p^f}\) and \(a=v_\ell(p^f-1)\). If \(1\le a<j\), raising an actual root to \(t=\ell^{j-a}\) gives a primitive root of conductor \(\ell^a c\) in \(K\). Its order still does not divide \((p^f-1)/\ell\). The same irreducible-binomial projection gives the shorter integer resultant with \(\Phi_{\ell^a c}\) in place of \(\Phi_{\ell^a}\). This can be applied for each eligible prime factor of a mixed conductor, and a collision must pass every resulting test. The replay below uses only pure 3-power conductors.

The auxiliary norm is nonzero over \(\mathbb Q\). For \(y=e^{i\theta}\) use conjugation to take \(0<\theta\le\pi\). If \(m\theta\le\pi/2\), its harmonic sum has nonnegative real part. Otherwise the tail of the full logarithm series past \(m\) has modulus at most \(1/((m+1)\sin(\theta/2))<2\), by summation by parts and the geometric-sum bound. The full real part is \(-\log|1-y|\ge-\log2\). Hence \(t+\Re\sum_{k\le m}y^k/k>t-2-\log2>0\) for \(t\ge3\). In particular the ordinary archimedean bound
\[
0<S_{a,j}(n)\le \bigl(D_m(t+H_m)\bigr)^{\varphi(\ell^a)}
\]
is valid. It is only an upper cutoff for a possible nonsplit collision, not a statement about finding an odd prime. \(H_m\) is the \(m\)-th harmonic number. The degree of the defining cyclotomic polynomial and the length of the harmonic sum each fall by the factor \(t\); the product of those two input-size parameters falls by \(t^2\).

The Lean module checks the power-basis projection for any field, its vanishing consequence in arbitrary extensions, finite-field irreducibility from the full primary-order hypothesis, and the cubic determinant used in the arithmetic replay. The gcd computations and the application to integer conductors are separate exact arithmetic and prose, not imported Lean assumptions.

## Exact check at the strict-Q3 anchor

For \(n=1323^2=1{,}750{,}329=3^6 7^4\), take \(U\) to be the upper part of \(R_9(n)\) after removing all primes at most \(n\). The replay gives
\[
R_9=73\cdot30529\cdot233713\cdot U,\qquad (U/7)=-1,
\qquad \gcd(U,R_3)=1.
\]
It matches the #537 GMP raw upper cofactor SHA-256
fa7a1b9193f134a58ff5d62b3dadb72cd5406f24ad59b1f343d48004ad4c6527.
The retained conductors after dropping 7-divisible ones are \(3,9,27,81,243,729\). At a 7-nonresidue prime, the dropped conductors have even residue degree and hence even rational valuation (#536). An odd-valuation prime of \(R_9\) must satisfy \(p\equiv1\bmod3\), as otherwise the residue degree already at conductor 3 is even.

For \(a=1,2,3,4,5\), the covered nonsplit strata are respectively \(j=3\ldots6,\ 3\ldots6,\ 4\ldots6,\ 5\ldots6,\ 6\). Thus a 7-inert odd-valuation prime of \(R_9\) cannot collide with any of \(R_{27},R_{81},R_{243},R_{729}\) in a nonsplit orbit. This conclusion includes primes larger than every enumerated cutoff; it is not a finite prime-table statement.

The tower replay uses \(\zeta_{3^a}^3=\zeta_{3^{a-1}}\) and
\[
N(A+Bx+Cx^2)=A^3+yB^3+y^2C^3-3yABC,\qquad x^3=y.
\]
The last quadratic step is \(N(A+By)=A^2-AB+B^2\). This is an integer polynomial algorithm: \(\Phi_{3^a}=1+Y^{3^{a-1}}+Y^{2\cdot3^{a-1}}\) gives a monic reduction without inverting anything. The same algorithm can be run modulo \(U\), regardless of whether \(U\) is composite, since the goal is \(\gcd(U,R)\). Three ordinary finite-field resultants check each row independently of the cubic recurrence; the first also reconstructs the coefficient residues directly from modular harmonic inverses and a separate LCM sieve.

For the split sector at \(j=3,4,5\), the complete actual norms \(R_{27},R_{81},R_{243}\) have respectively 45,449,351, 136,348,054 and 409,044,161 bits and are each coprime to \(U\). Their computation uses the same tower at \(a=j\), where there is no shortening. The \(R_{243}\) exact reference took 4 minutes 40 seconds wall time; the modular version below avoids computing the full absolute norm when only its gcd matters.

At \(j=a=6\), reducing each cubic step modulo \(U\) produces a residue of bit length 15,149,744 with gcd 1 (7 minutes 3 seconds wall time). Thus \(U\) is coprime to **every** other retained factor, including the fully split sector. The finite-field controls passed also in this modular replay.

It follows that there exists a prime \(p>4{,}000{,}000{,}000\) with
\[
p\equiv1\bmod3,\qquad (p/7)=-1,\qquad
v_p\bigl(\operatorname{disc}(F_{1323^2})\bigr)\text{ odd}.
\]
Indeed the negative 7-symbol of \(U\) forces a 7-nonresidue prime of odd valuation in \(U\). The exact complete cutoff of #537 excludes such primes up to four billion for the **same** cofactor (SHA-256 above); that sieve is reused, not re-enumerated here. The gcds exclude all other retained factors and the 7-divisible factors have even exponents there. The disc-to-product identity (#539) preserves parity because its rescaling factors are units at this prime. This upgrades #537 from individual-factor existence to full-discriminant survival without identifying the prime itself. The anchor was already known to have nonsquare discriminant; the new assertion is the above-four-billion survivor.

## Replay

    g++ -Wall -Wextra -Werror -O3 -std=c++17 -pthread \
        Yamamura/Research/check_harmonic_decimation_cut.cpp -lgmpxx -lgmp -o /tmp/yama-decimate
    /tmp/yama-decimate /tmp/yama-dec-upper.raw
    sha256sum /tmp/yama-dec-upper.raw
    # Python 3.12.16, python-flint 0.9.0; GCC 14.2.0, GMP 6.3.0.
    for j in 4 5 6; do
      for a in $(seq 3 $((j-1))); do
        python3 Yamamura/Research/check_harmonic_decimation_tower.py \
            /tmp/yama-decimate /tmp/yama-dec-upper.raw "$a" "$j"
      done
    done
    for j in 3 4 5 6; do
      python3 Yamamura/Research/check_harmonic_decimation_tower.py \
          /tmp/yama-decimate /tmp/yama-dec-upper.raw "$j" "$j" --mod-only
    done

The C++ replay covers the eight \((a,j)\) rows with \(a=1,2\) and \(3\le j\le6\), plus the complete \(R_3,R_9\) checks. The loop covers the six rows with \(3\le a<j\le6\). These fourteen exact gcds are all 1. The largest of these full short norms has 136,369,222 bits. Separately, 48 signed synthetic inputs at conductors \(3,9,\ldots,729\), and 144 reductions of them over composite moduli, agree with ordinary integer resultants (Python Random seed 20261210, eight coefficient vectors per conductor with coefficients from −100 to 100; moduli 21, 1234567 and \(2^{105}-5\)).

Representative exact shortened row ((a,j)=(3,4)): 5.074 seconds wall time and 72,472 KiB peak child RSS, including three ordinary resultant controls. Lean 4.36.0 project verifier: 4,224 build jobs, two kernel-replayed modules, and eight Python harness tests passed. The patched module has nine direct and 3,766 transitive imports. The project remains open.

**What this does not select.** An odd-exponent prime of the exact \(R_9\) already lies in \(1+3\mathbb Z/3^h\mathbb Z\). This group has odd order, so raising to the second power is an automorphism. Merely adding congruences modulo higher powers of 3 cannot distinguish odd-exponent primes that are split modulo \(3^h\) from extra contributions of even exponent. A uniform route still needs actual support information in the fully split sector, or a different structural source of an odd-valuation prime. The decimation result alone does not assert a uniform gcd of 1.

## Lean verification status

`Yamamura.Research.HarmonicDecimation` compiles under Lean 4.36 and is kernel-checked: power-basis coordinate identities, the shifted truncated logarithm coordinate extraction, the decimation vanishing implication — a vanishing actual harmonic value at a nonsplit prime-power conductor forces the shortened logarithm of length `n/t` at the lower conductor, prime-power binomial irreducibility inputs, adjoined-root versions, and the relative cubic determinant identity. Registered as graph node `harmonic-decimation-input`. The exact cofactor sieve, R729 modular computation, and uniform fully split support remain unformalized.
