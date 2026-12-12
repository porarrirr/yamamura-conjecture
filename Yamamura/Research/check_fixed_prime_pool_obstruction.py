"""Integer-only certificates of whole Q3 blocks missed by fixed prime pools."""
from math import isqrt

ROWS = (
    (2726, ((3,1720),(5,1174),(7,971),(11,788))),
    (7386, ((3,4660),(5,3181),(7,2631),(11,2135),(13,1996),(17,1807))),
)
for k, pool in ROWS:
    a=2**k
    lo,hi=3*a//2,7*a//4
    for p,e in pool:
        assert p>2 and all(p%d for d in range(2,isqrt(p)+1)) and e>0
        b=p**e
        assert 7*b<8*a and 7*a<8*b
        assert b<=lo<hi<2*b<=p*b
    roots=(isqrt(hi-1)+1)//2-(isqrt(lo-1)+1)//2
    assert roots>0
    print(f"k={k}: {len(pool)} odd-prime windows; {len(str(roots))} digits in Q3 root count")
