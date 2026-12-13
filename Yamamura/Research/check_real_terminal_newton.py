"""Low-storage prime terminal: real pairing, traces, and Newton identities."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
from random import Random
from time import monotonic
from math import comb
from flint import fmpz, fmpz_poly as Z
from sympy import isprime
import resource
from check_packet_collision_ledger import helper
T = None
from check_prime_terminal_norm_jet import real_prime_jet

def pairing(q,A,J,directory=None):
    k=(q-1)//2
    def fold(f):
        out=[fmpz(0)]*q
        for i,c in enumerate(f):out[i%q]+=c
        return out
    a,b=fold(A),fold(J)
    def symmetric(t):
        u=sum(a[i]*a[(i-t)%q] for i in range(q))
        v=sum(b[i]*(a[(i-t)%q]+a[(i+t)%q]) for i in range(q))
        return u,v
    values=[]
    for t in range(k+1):
        f=directory/f'paired-coeff-{t}.tensor' if directory else None
        if f and f.exists():
            d,row=T.read_record(f)
            assert d==q and len(row)==2 and all(j.degree()<=0 for j in row)
            value=tuple(j[0] for j in row)
        else:
            stamp=monotonic(); value=symmetric(t)
            if f:
                T.write_record(f,q,tuple(Z([j]) for j in value))
                print("paired coefficient",t,round(monotonic()-stamp,3),
                      resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        values.append(value)
    s=[Z([2]),Z([0,1])]
    for _ in range(2,k+1):s.append(s[-1].left_shift(1)-s[-2])
    poly=1+sum(s[1:],Z([0]))
    v=tuple((Z([values[0][j]])+sum((values[t][j]*s[t] for t in range(1,k+1)),Z([0])))%poly for j in (0,1))
    return poly,v

def newton(q,A,J,directory=None):
    k=(q-1)//2
    s=[Z([2]),Z([0,1])]
    for j in range(2,k+1):s.append(s[-1].left_shift(1)-s[-2])
    R=1+sum(s[1:],Z([0]))
    if directory:
        directory.mkdir(parents=True,exist_ok=True)
        f=directory/'paired.tensor'
    else:f=None
    if f and f.exists():
        d,V=T.read_record(f);assert d==q and len(V)==2
    else:
        _,V=pairing(q,A,J,directory)
        if f:T.write_record(f,q,V)
    v,j=V
    traces=[]
    for i in range(2*k-1):
        n=sum(comb(i,h)*(q-1 if (i-2*h)%q==0 else -1) for h in range(i+1))
        z,r=divmod(n,2);assert r==0;traces.append(z)
    def dual(f):
        return [sum(f[t]*traces[t+i] for t in range(k)) for i in range(k)]
    tv=dual(v);tj=dual(j)
    def trace(f,g):return sum(f[i]*g[i] for i in range(k))
    monomials=[(Z([1]).left_shift(i))%R for i in range(2*k-1)]
    def mul(P,Q):
        if (P.height_bits()+Q.height_bits())<100000000:
            return P*Q%R
        out=[fmpz(0)]*k
        for a,x in enumerate(P):
            for b,y in enumerate(Q):
                if x and y:
                    c=x*y
                    for i,h in enumerate(monomials[a+b]):
                        if h:out[i]+=h*c
        return Z(out)
    P=Z([1]); S=[fmpz(0)]; U=[fmpz(0)]
    start=0
    if directory:
        for t in range(k-1,0,-1):
            f=directory/f'power-{t}.tensor'
            if f.exists():
                d,Q=T.read_record(f); assert d==q and len(Q)==1
                start=t;P=Q[0];break
    for i in range(1,k+1):
        t=monotonic()
        f=directory/f'trace-{i}.tensor' if directory else None
        if f and f.exists():
            d,Q=T.read_record(f);assert d==q and len(Q)==2 and all(g.degree()<=0 for g in Q)
            s,u=(g[0] for g in Q)
        else:
            assert i>=start+1
            s=trace(P,tv);u=i*trace(P,tj)
            if f:T.write_record(f,q,(Z([s]),Z([u])))
        S.append(s);U.append(u)
        if start<i<k:
            P=mul(P,v)
            if directory:
                T.write_record(directory/f'power-{i}.tensor',q,(P,))
                prior=directory/f'power-{i-1}.tensor'
                if prior.exists():prior.unlink()
        if directory:
            print("Newton trace",i,s.bit_length(),round(monotonic()-t,3),
                resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    del P,v,j
    E=[fmpz(1)];D=[fmpz(0)]
    for i in range(1,k+1):
        e,r=divmod(sum((-1)**(a-1)*E[i-a]*S[a] for a in range(1,i+1)),i)
        d,s=divmod(sum((-1)**(a-1)*(D[i-a]*S[a]+E[i-a]*U[a]) for a in range(1,i+1)),i)
        assert not r and not s
        E.append(e);D.append(d)
    return E[k],D[k]

if __name__=='__main__':
    ap=ArgumentParser(__doc__)
    ap.add_argument('tensor_helper',type=Path)
    ap.add_argument('--degree',type=int,default=231**2);ap.add_argument('--conductor',type=int)
    ap.add_argument('--input',type=Path);ap.add_argument('--parts',type=Path)
    ap.add_argument('--output',type=Path)
    p=ap.parse_args()
    T=helper(p.tensor_helper)
    if not p.input:
        r=Random(121)
        for q in (3,5,7,11,13,17,19,23):
            for _ in range(5):
                v=tuple(Z([r.randrange(-95,96) for _ in range(q)]) for _ in range(2))
                a=newton(q,*v)
                assert a==real_prime_jet(q,*v)==T.norm(q,v)
        for v in [(Z([1,2,3]),Z([2,3,4])), (Z([0]),Z([1])), (Z([3]),Z([0]))]:
            with TemporaryDirectory() as d:
                assert newton(11,*v,Path(d))==newton(11,*v,Path(d))==T.norm(11,v)
        v=(T.harmonic(231**2,11),Z([1]))
        actual=newton(11,*v)
        assert actual==real_prime_jet(11,*v)==T.norm(11,v)
        assert T.modular_packet_controls(231**2,11,actual)>=2
        print('40 exact test comparisons, 3 restart controls, and exact actual order-11 match')
    else:
        assert p.conductor and p.output
        q,v=T.read_record(p.input)
        assert q>2 and isprime(q) and p.conductor%q==0 and p.degree%p.conductor==0
        z=newton(q,*v,p.parts)
        print('absolute norm jet',[(a.bit_length(),T.digest(a)) for a in z])
        assert T.modular_packet_controls(p.degree,p.conductor,z)>=2
        T.write_record(p.output,p.conductor,tuple(Z([a]) for a in z))
