#!/usr/bin/env python3
"""Independent square and cubic stage worker for the highest 231² primitive ninth norm."""
from argparse import ArgumentParser
from pathlib import Path
from time import monotonic
from math import lcm
import resource
from flint import nmod_poly as F
from sympy import divisors
from check_primitive_ninth_relative_norm import load_tensor

def stage(T,which,out,square=None,verify_only=False):
    # X has order 9m; Y=X^9, theta=X*Y^(-9^(-1) mod m), eta=theta^3.
    # The relevant part of A is theta^c times (u+eta*v).
    n=53361
    m=n//9
    c=1 if which.startswith('v') else 2
    cube=which.endswith('-cubic')
    a=pow(9,-1,m)
    if verify_only:
        e,result=T.read_record(out)
        assert e==m and len(result)==2
    else:
        assert not out.exists()
        start=monotonic()
        ring=T.tensor(m)
        rows=T.harmonic_sections(n,n,9)
        b=[ring.reduce(T.rotate(rows[i],a*i,m)) for i in (c,c+3,c+6)]
        u,v=ring.reduce(b[0]-b[2]),ring.reduce(b[1]-b[2])
        del rows,b
        def mul(x,y):return ring.reduce_cyclic(ring.conv(x,y))
        if cube:
            assert square
            e,uv2=T.read_record(square)
            assert e==m and len(uv2)==2
            x,y=uv2
            xu,yv=mul(x,u),mul(y,v)
            z,w=ring.reduce(xu-yv),ring.reduce(mul(x+y,u+v)-xu-2*yv)
            for _ in range(c):
                z,w=-w,ring.reduce(z-w)
            result=(z,w)
            del x,y,xu,yv,uv2
        else:
            uu,vv=mul(u,u),mul(v,v)
            uv=mul(u,v)
            result=(ring.reduce(uu-vv),ring.reduce(2*uv-vv))
            del uu,vv,uv
        del u,v
        print(which,'exact seconds / peak KiB',round(monotonic()-start,3),
              resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    # Separate verification by squaring the original-index mod-3 strip
    # or cubing directly in the full cyclotomic quotient, not by tensor arithmetic.
    L=lcm(*range(1,n+1))
    theta=(1-9*a)%n
    for p in (998244353,1000000007,1000000009):
        X=F([0,1],p)
        cycl={}
        for r in map(int,divisors(n)):
            G=X**r-1
            for s,Q in cycl.items():
                if r%s==0:
                    G,R=divmod(G,Q)
                    assert not R
            cycl[r]=G
        C=cycl[n]
        raw=[0]*n
        ell=L%p
        for j in range(c,n+1,3):
            raw[j%n]=ell*pow(j,-1,p)%p
        V=F(raw,p)%C
        encoded=[0]*n
        for i,f in enumerate(result):
            for k,z in enumerate(f):
                index=(9*k+((0 if cube else 2*c)+3*i)*theta)%n
                encoded[index]=(encoded[index]+int(z%p))%p
        value=V*V%C
        if cube:value=value*V%C
        assert value==F(encoded,p)%C
        print(which,'literal strip',p,'PASS',flush=True)
    if not verify_only:
        T.write_record(out,m,result)

if __name__=='__main__':
    p=ArgumentParser(__doc__)
    p.add_argument('tensor_helper',type=Path)
    p.add_argument('--mode',choices=('v2','w2','v-cubic','w-cubic'),required=True)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--verify-only',action='store_true')
    p.add_argument('--square',type=Path)
    a=p.parse_args()
    stage(load_tensor(a.tensor_helper),a.mode,a.output,a.square,a.verify_only)
