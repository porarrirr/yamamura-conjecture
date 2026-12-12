from flint import nmod_poly as F
from math import comb,isqrt,lcm
from functools import lru_cache
from hashlib import sha256
from argparse import ArgumentParser
from runpy import run_path
from pathlib import Path
from time import monotonic

p=379
b=261
n0=315**2
s0=315
roots=(196,225)
t0=monotonic()
TRACE_SHA='e527719da0843c4d9ff5a8617b7d003641422ae6b42d171d031c3a057df5f29e'
def msg(*v):print(round(monotonic()-t0,3),*v,flush=True)

@lru_cache(None)
def moments(m,a,z,M):
    if not m:return (0,)*a
    if m==1:return (1,)+(0,)*(a-1)
    k=m//2
    L=moments(k,a,z,M)
    w=pow(z,k,M)
    R=[(L[j]+w*sum(comb(j,i)*pow(k,j-i,M)*L[i] for i in range(j+1)))%M for j in range(a)]
    if m%2:
        w=pow(z,m-1,M)
        R=[(v+w*pow(m-1,j,M))%M for j,v in enumerate(R)]
    return tuple(R)

@lru_cache(None)
def block_sums(p,a,z):
    M=p**a
    return tuple(sum(pow(z,r,M)*pow(r,-1,M)*pow(-p*pow(r,-1,M),l,M)
                     for r in range(1,p))%M for l in range(a))

def band_sum(B,a,base,p0=p):
    M=p0**a
    z=pow(base,p0**(a-1),M)
    assert pow(z,p0,M)==z
    q,c=divmod(B,p0)
    S=sum(k*l for k,l in zip(moments(q,a,z,M),block_sums(p0,a,z)))
    S+=sum(pow(z,q+r,M)*pow(q*p0+r,-1,M) for r in range(1,c+1))
    return S%M

def prefix_val(ds,base,a=None,p0=p):
    a=len(ds) if a is None else a
    assert 0<a<=len(ds)
    B=0;v=0
    for j in range(a):
        B=p0*B+ds[j]
        v+=p0**j*band_sum(B,a-j,base,p0)
    return v%p0**a

def digit_controls():
    from random import Random
    rng=Random(379)
    for a in range(1,5):
        M=p**a
        for r in roots:
            z=pow(r,p**(a-1),M)
            for i in range(6):
                B=rng.randrange(1,5000)
                v=sum(pow(z,i,M)*pow(i,-1,M) for i in range(1,B+1) if i%p)
                assert band_sum(B,a,r)==v%M
    msg('literal band controls',48)

def candidates():
    zero=0
    result={}
    # Move the next trailing digit while leaving every earlier digit fixed.
    def residues(ds,r):
        a=len(ds)+1
        M=p**a
        start=prefix_val((*ds,0),r)
        out=[start]
        w=pow(r,sum(x*p**(len(ds)-i) for i,x in enumerate(ds)),p)
        power=p**(a-1)
        for j in range(1,p):
            w=w*r%p
            out.append((out[-1]+power*(w*pow(j,-1,p)%p))%M)
        assert out[-1]==prefix_val((*ds,p-1),r)
        return out
    for c,(A,B) in enumerate(zip(residues((b,),roots[0]),residues((b,),roots[1]))):
        if A or not B:
            continue
        for d,A2 in enumerate(residues((b,c),roots[0])):
            if A2:continue
            zero+=1
            base=(b,c,d)
            for e,A3 in enumerate(residues(base,roots[0])):
                if not A3:continue
                u=A3//p**3
                v=B//p
                unit=81*pow(77*228,-1,p)*u*v%p
                cunit=pow(unit,(p-1)//2,p)
                if cunit not in result:
                    result[cunit]=(base+(e,),u,v,unit)
            if len(result)==2:
                msg('first two-deep prefix solutions',zero)
                return result
    return result

def freeze():
    X=F([0,1],p)
    H=F([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
    G=H.gcd(X.pow_mod(n0,H)-1)
    assert G==(X-roots[0])*(X-roots[1]) and G(1)
    f=H*(X-1)*G
    D=[(h.degree(),k) for h,k in f.factor()[1] if h!=X]
    assert all(k<p for _,k in D)
    T=lcm(2,p,*(p**d-1 for d,k in D))
    msg('freeze period bits',T.bit_length(),'factor degrees',D)
    return T

def at_q3(ds,T,start=None):
    k=len(ds)-1
    assert k>=0
    A=0
    for x in ds:A=p*A+x
    e=start or max(k+1, (2*T.bit_length()+30)//(p.bit_length()-1)+k)
    z=p**(e-k)
    for _ in range(2000):
        lo,hi=A*z,(A+1)*z-1
        pow2=1<<(lo.bit_length()-1)
        for Q in (pow2,2*pow2):
            a=max(lo,(6*Q)//4+1)
            b0=min(hi,(7*Q-1)//4)
            if a>b0:continue
            sl=isqrt(a-1)+1
            s=sl+((s0-sl)%T)
            if s*s<=b0:
                assert s%2 and s%p and (s-s0)%T==0
                assert not s%63 and s%189 and not(s*s)%189
                assert 6*Q<4*s*s<7*Q
                return e,s
        e+=1;z*=p
    raise AssertionError("no Q3 constructed")

def main(file=None):
    digit_controls()
    R=candidates()
    assert set(R)=={1,p-1},R
    T=freeze()
    if file:
        assert sha256(file.read_bytes()).hexdigest()==TRACE_SHA
    H=run_path(str(file)) if file else None
    for sq,(ds,u,w,unit) in sorted(R.items()):
        e,s=at_q3(ds,T)
        n=s*s
        assert prefix_val(ds,roots[0])==p**3*u
        assert prefix_val(ds,roots[1],2)==p*w
        msg('actual anchor bits',s.bit_length(),'e',e,'digits',ds,
            'local roots',roots,'depths',(3,1),'divided units',(u,w),'unit',unit)
        msg('explicit square root',s)
        if H:
            assert H['phase_digits'](n,p,4)==ds
            v=H['trace_profile'](n,p)
            msg('independent trace replay',v)
            assert v[0]==(sq==1) and v[2:4]==(4,unit)
            if sq==1:
                for q in (5,7,11,13,17,19,23,29,31):
                    if n%q==0:continue
                    row=H['trace_profile'](n,q)
                    if not row[0]:
                        msg('independent rational witness',q,row)
                        break
                else:
                    raise AssertionError('square-local anchor needs a separate witness')
if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--trace-helper',type=Path)
    a=parser.parse_args()
    main(a.trace_helper)
