# Absence of anharmonic pairs is not an angular selector

A possible use of the reflected finite-log relation is to select a
prime just above the degree, show the non-inversion anharmonic pair
tests are empty, and infer that the local discriminant is nonsquare.
The last inference is false, even at strict-Q3 prime-square degrees.

Take \(n=41^2=1681\), \(p=1723\), and gap 42. The complete stationary
gcd is 1. The residue field even has nonidentity complementary order-41
torsion roots \(262,1462\), but their actual harmonic values are
\(1517,854\), and the actual full normalized resultant is \(451\),
a nonzero square mod \(1723\). In contrast at \(n=25,p=101\) and
\(n=49,p=197\) the corresponding complete regular units are nonsquares.
The same absence-of-pairs conclusion permits either angular character.

Replay `python3 Yamamura/Research/check_above_degree_additive_support.py`.
The [proof and exact gates](../strategies/above-degree-additive-support.md)
only eliminate particular additive patterns of support. Inversion and
pairs unrelated by those Möbius transformations require their own
arguments; a nonsquare witness still needs a separate selection proof.
