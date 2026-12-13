from pathlib import Path
from flint import nmod_poly as F
from sys import argv
from check_packet_collision_ledger import helper
T = helper(Path(argv[1]))
q, r, k = 11,3,5
d,left=T.read_record(Path(argv[2])); e,row=T.read_record(Path(argv[3]))
assert (d,e)==(q*q,q)
for p in (998244353,1000000007,1000000009):
    X=F([0,1],p)
    C=F([int(i%q==0) for i in range(q*q-q+1)],p)
    low=F([1]*q,p)
    pair=[F([int(x%p) for x in f],p)%C for f in left]
    def translate(f):
        a=[0]*d
        for i,x in enumerate(f):a[i*(1+q*k)%d]=x
        return F(a,p)%C
    a,b=pair
    c,h=map(translate,pair)
    P=((a*c)%C,(a*h+b*c)%C)
    expected=[F([int(x%p) for x in f],p)%low for f in row]
    assert [F(list(f)[r::q],p)%low for f in P]==expected
    print('literal absolute-polynomial row',p,'PASS')
