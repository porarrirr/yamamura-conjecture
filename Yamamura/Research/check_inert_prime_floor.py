"""Read a complete ascending split-prime list from the companion sieve."""
from itertools import islice
from pathlib import Path
from sys import stdin,argv
from flint import fmpz
from sympy import primerange
from check_mixed_inert_packet_overlap import N,product_tree

Q=fmpz(int(Path('/tmp/yam33-chart.hex').read_text().splitlines()[1],16))
limit=int(argv[1])
total=0
last=N
small=[]
while True:
    batch=[int(s) for s in islice(stdin,20000)]
    if not batch:break
    assert batch[0]>last and all(a<b for a,b in zip(batch,batch[1:]))
    assert batch[-1]<=limit and all(p%66==1 for p in batch)
    small.extend(p for p in batch if p<=1000000)
    assert Q.gcd(product_tree(list(map(fmpz,batch))))==1
    last=batch[-1]
    total+=len(batch)
assert small==[p for p in primerange(N+1,min(limit,1000000)+1) if p%33==1]
if limit==10**9:
    assert total==2541758
print("excluded eligible split primes",total,"through",limit,flush=True)
