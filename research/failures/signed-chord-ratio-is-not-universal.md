# Actual Q3 cancelling roots can fail the signed chord-ratio condition

Ref [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1) and [the four-root strategy](../strategies/additive-four-root-cut.md).

**Rejected hypothesis:** whenever two above-degree stationary contributions cancel at a strict-Q3 odd square, their nontrivial chord ratio \(w=(1-y)/(1-x)\) lies in \(\pm\mu_n\). This hypothesis would make a group Sidon cut apply to every pair, rather than just the selected signed-ratio configuration.

At \(n=7137^2=50,936,769,\ p=67,915,693\), [the pinned #471 exhaustive audit](https://github.com/porarrirr/yamamura-conjecture/blob/e988a0a99983543e501eece162eb1aaa6a94a6e5/research/failures/diagonal-signed-pair-local-square.md) gives the only two stationary roots \(41678604,30971853\), both depth one, with a square full angular unit. The new direct C++ calculation independently evaluates these two roots in the ring modulo \(p^2\), reproducing both digits \(43337472,23607830\). It then gives \(w=33229713,\ w^n=21096478\), neither 1 nor \(-1\) modulo \(p\). It does not repeat the entire #471 complement product. The underlying discriminator had a local-square outcome at this prime even without a signed-ratio edge; this is not a square rational discriminant.

In contrast the #615 example \(n=459,p=919\) has \(w^n=-1\). Both signs must therefore be allowed in any correct statement identifying a proper additive relation. A further torsion-only control at \(p=43,n=21\) links two points in different Möbius orbits, so the cut is genuinely broader than one-orbit exclusions while still incomplete.

Replay: g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/check_signed_chord_obstruction.cpp -o /tmp/signed-chord; /tmp/signed-chord; python3 Yamamura/Research/check_additive_four_root_cut.py.
