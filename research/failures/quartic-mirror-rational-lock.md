# Transporting all quartic phases from a square source cannot rescue the scalar sign

See [quartic relative ray transport](../strategies/quartic-relative-ray-transport.md)
and [issue #1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
The statements below reject a pair of auxiliary routes, not the conjecture.

1. **False rescue claim.** If a rationally square collision site has
   a visible difference-two defect, transporting its full quartic
   inverse word to a stationary-free split prime can force a nonsquare
   rational unit there. In fact the square of the product of all
   transported phases is exactly the rational sign. The whole word
   from a locally square source always has scalar sign +1. This also
   holds for complete transport via arbitrary Kummer characters of
   that local field, not only via its valuation character.

2. **False partial determination claim.** Even all raw inverse phases
   in the two overlapping packets need not determine the scalar
   sign. At actual \(n=3579^2\), the two orders 3 and 9 have shared
   odd depths at 19, and one orientation has opposite depths 2 and 0.
   The complete raw word of those orders is \((1,0,3,0)\) both at
   27361 and at 75169, with the certified choices of ninth and fourth
   roots. The first full unit is \(4003\), nonsquare modulo 27361;
   the second is \(18940\), square modulo 75169. Both have no
   stationary contacts. The exact rank test in the strategy note
   proves all six omitted rational packet classes independent modulo the
   four raw ratios for this degree, not merely the observed word.

Run the independent modular gcd, resultant and residue checks with
~~~sh
python3 Yamamura/Research/check_quartic_ray_transport.py --scan
~~~

The obstruction is the rational order-two Kummer class \(D^2\):
it is contained in the complete subgroup and can be independent
of a partial subgroup. It is not enough to increase the order of
the angular character or count more phases. A successful uniform
approach must prove a negative value on the scalar class or prove
its independence using additional harmonic arithmetic.
