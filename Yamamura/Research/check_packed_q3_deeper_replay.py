"""Independent per-degree replay of the packed rank certificates (FLINT and SymPy)."""
from math import isqrt, prod
from time import monotonic
import resource
import sys
from flint import nmod_poly
from sympy import factorint, integer_nthroot, n_order, primerange, sieve

LIMIT=1699
SMALL=list(map(int,primerange(3,LIMIT+1)))


def insert(row,basis):
    while row:
        pivot=(row&-row).bit_length()-1
        if pivot not in basis:
            basis[pivot]=row
            return True
        row^=basis[pivot]
    return False


def panel(k):
    N=1<<k
    lo=int(integer_nthroot(7*N//12,3)[0])+1
    hi=int(integer_nthroot(3*N//4,3)[0])
    ps=[]
    for p in map(int,sieve.primerange(lo,hi+1)):
        if p%8!=3:
            continue
        d=int(n_order(-2,p))
        step=prod(int(l)**((v+1)//2) for l,v in factorint(d).items())
        assert 2*p**3<=3*N//2 and p**4>7*N//4 and 7*N//4<3*p**3
        ps.append((p,step))
    ps.sort(key=lambda row: (-row[1],row[0]))
    basis={}
    ret=[]
    miss=0
    for p,step in ps:
        row=sum((pow(q,(p-1)//2,p)==p-1)<<j for j,q in enumerate(SMALL))
        miss+=not insert(row,basis)
        ret.append((p,step,row))
        if miss==72:
            break
    assert miss==72 and len(basis)==len(SMALL)
    return ret


def small_resultant(m,p):
    x=nmod_poly([0,1],p)
    g=x*(x+2)
    q,rem=divmod(x.pow_mod(m,g*(x-1))-1,x-1)
    assert rem.is_zero()
    return int(g.resultant(q))%p


def source_controls():
    pairs=[(53,11),(55,11),(63,11),(119,19),(125,19),(139,19)]
    for s,p in pairs:
        n=s*s
        assert 2*p**3<=n<3*p**3 and n<p**4
        coeff=[0]*(2*p**3+1)
        coeff[p**3]=1
        coeff[2*p**3]=pow(2,-1,p)
        H=nmod_poly(coeff,p)
        for m in (s,n):
            S=nmod_poly([1]*m,p)
            expected=small_resultant(m,p)*pow(2,1-m,p)%p
            assert int(H.resultant(S))==expected
    return 2*len(pairs)


def last_null_mask(panel_rows):
    pivots={}
    last=0
    for j,(_,_,r) in enumerate(panel_rows):
        m=1<<j
        while r:
            i=(r&-r).bit_length()-1
            if i not in pivots:
                pivots[i]=(r,m)
                break
            z,q=pivots[i]
            r^=z
            m^=q
        if not r:
            last=m
    assert last&(1<<(len(panel_rows)-1))
    x=0
    for j,(_,_,row) in enumerate(panel_rows):
        if last>>j&1:
            x^=row
    assert x==0
    return last


def run():
    start=monotonic()
    dense=source_controls()
    count=singular=controls=degrees=0
    start_k,end_k=map(int, sys.argv[1:]) if len(sys.argv)>1 else (69,72)
    for k in range(start_k,end_k+1):
        N=1<<k
        a=(isqrt(3*N//2-1)+1)|1
        b=isqrt(7*N//4-1)
        degrees+=(b-a)//2+1
        ps=panel(k)
        print('independent block',k,'roots',(b-a)//2+1,'first',a,'last',b if b%2 else b-1,'panel',len(ps),flush=True)
        tests={a,a+2,(a+b)//2|1,b if b%2 else b-1}
        tests.update(a+2*((i*104729)%((b-a)//2+1)) for i in range(1,13))
        forced=set()
        mask=last_null_mask(ps)
        step=ps[-1][1]
        masked=( ((a+step-1)//step) | 1 )*step
        assert masked<=b and mask>>(len(ps)-1)&1
        tests.add(masked)
        forced.add(masked)
        for p,step,_ in ps[:12]:
            v=((a+step-1)//step)|1
            s=v*step
            if s<=b:
                tests.add(s)
                forced.add(s)
        assert forced
        for s in tests:
            assert a<=s<=b and s%2
            n=s*s
            base,aug={},{}
            had=False
            for i,(p,step,r) in enumerate(ps):
                u=(1-pow(-2,s,p))*pow(3,-1,p)%p
                v=(1-pow(-2,n,p))*pow(3,-1,p)%p
                assert (v==0)==(s%step==0)
                if i in (0,1,2,len(ps)-1):
                    assert u==small_resultant(s,p) and v==small_resultant(n,p)
                    controls+=2
                if v==0:
                    had=True
                    continue
                assert u!=0
                ua=(pow(u,(p-1)//2,p)==p-1)
                vb=(pow(v,(p-1)//2,p)==p-1)
                insert(r,base)
                insert(r|(ua<<len(SMALL))|(vb<<(len(SMALL)+1)),aug)
            assert len(aug)-len(base)==2
            if s in forced:
                assert had
            if s==masked:
                # This valid static dependence is erased at its last row;
                # the recomputed surviving rank above still certifies it.
                assert any((mask>>j&1) and s%t==0 for j,(_,t,_) in enumerate(ps))
            count+=1
            singular+=had
    print("PASS",degrees,"enumerated counts;",count,"sample ranks;",singular,
          "with erasure;",controls,"independent small resultants;",dense,
          "dense source resultants;",monotonic()-start,"s;",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,"KiB")


if __name__=="__main__":
    run()

