"""Exact norm and first jet using Gaussian period compression.

Place the pinned check_q79_relative_base.py alongside this file, or on
PYTHONPATH. With no arguments, run small exact and deformation controls.
Pass --checkpoint /path/relative-6241.bin to run the full upper result.
"""
from argparse import ArgumentParser
from math import lcm
from pathlib import Path
from struct import unpack,pack
from time import monotonic
from hashlib import sha256
from flint import fmpz, fmpz_poly, nmod_poly
from check_q79_relative_base import (Packet, exact_norm_dual, folded,
                                      relative_constant_channel)
from sympy import divisors, primitive_root

def get(f):
    k,=unpack('<I',f.read(4))
    b=f.read(k)
    assert len(b)==k
    return int.from_bytes(b,'little',signed=True)

def put(f,z):
    b=int(z).to_bytes(max(1,(int(z).bit_length()+8)//8),'little',signed=True)
    f.write(pack('<I',len(b))+b)
    
class Periods:
    def __init__(self,q,d):
        assert (q-1)%d==0
        self.q,self.d=q,d
        self.g=g=int(primitive_root(q))
        self.cosets=ss=[[pow(g,k,q) for k in range(i,q-1,d)] for i in range(d)]
        self.reps=[s[0] for s in ss]
        self.table=[]
        for a in ss:
            row=[]
            for b in ss:
                c=[0]*q
                for x in a:
                    for y in b:
                        c[(x+y)%q]+=1
                v=[c[r]-c[0] for r in self.reps]
                assert all(all(c[k]-c[0]==u for k in s) for u,s in zip(v,ss))
                row.append(v)
            self.table.append(row)
    def project(self,p):
        c=p.coeffs()
        c.extend([0]*(self.q-len(c)))
        c=[a-c[0] for a in c]
        v=[c[i] for i in self.reps]
        assert all(all(c[k]==u for k in s) for u,s in zip(v,self.cosets))
        return v
    def poly(self,v):
        c=[0]*self.q
        for s,u in zip(self.cosets,v):
            for i in s:
                c[i]=u
        return Packet(self.q).reduce(fmpz_poly(c))
    def mul(self,a,b):
        c=[fmpz(0)]*self.d
        for i,x in enumerate(a):
            for j in range(i,len(b)):
                v=x*b[j]
                if j!=i:
                    v+=a[j]*b[i]
                for k,r in enumerate(self.table[i][j]):
                    if r:
                        c[k]+=r*v
        return c
    def jmul(self,a,b):
        x=self.mul(a[0],b[0])
        u=self.mul(a[0],b[1]);v=self.mul(a[1],b[0])
        return x,[r+s for r,s in zip(u,v)]
    @staticmethod
    def tr(a,n):
        return tuple(v[-n:]+v[:-n] for v in a) if n else a
    def orbit(self,a,n):
        if n==1:
            return a
        k=n//2
        b=self.orbit(a,k)
        c=self.jmul(b,self.tr(b,k))
        if n%2:
            c=self.jmul(c,self.tr(a,n-1))
        return c
    def scalar_mul(self,a,b):
        k=0
        c=fmpz(0)
        for i,x in enumerate(a):
            for j in range(i,len(b)):
                r=self.table[i][j][k]
                if not r:
                    continue
                v=x*b[j]
                if j!=i:
                    v+=a[j]*b[i]
                c+=r*v
        return -c
    def norm(self,a):
        assert self.d%2==0
        b=self.orbit(a,self.d//2)
        c=self.tr(b,self.d//2)
        return (self.scalar_mul(b[0],c[0]),
                self.scalar_mul(b[0],c[1])+self.scalar_mul(b[1],c[0]))

CHECKPOINT_SHA = '069516ba10ddaba8db1e38f45601a9665459d01264e745e5feb78bad6fcc8fdf'

def descend(q, d, pair):
    E = Periods(q, d)
    z = Packet(q).orbit(pair, pow(E.g, d, q), (q-1)//d)
    return E, tuple(E.project(p) for p in z)

def check_small(q, shift):
    n=q*q; L=lcm(*range(1,n+1))
    R=Packet(n); A=Packet(q)
    a=folded(n,n,L)+fmpz_poly([shift])
    pair=(R.reduce(a),fmpz_poly([1]))
    W,J=exact_norm_dual(n,*pair)
    U,V=relative_constant_channel(R,pair,q)
    for d in map(int,divisors(q-1)):
        if d%2:
            continue
        E,c=descend(q,d,(U,V))
        x,y=map(E.poly,c)
        assert (x,y)==A.orbit((U,V),pow(E.g,d,q),(q-1)//d)
        b=E.jmul(c,E.tr(c,1))
        assert tuple(map(E.poly,b))==A.mul((x,y),A.translate((x,y),E.g))
        assert E.norm(c)==(W,J),(q,d,shift)
    return W.gcd(J)

def check_split(q,W,J):
    n=q*q; L=lcm(*range(1,n+1))
    for p in (37447,112339,137303,174749,224677):
        assert (p-1)%n==0
        g=int(primitive_root(p))
        r=pow(g,(p-1)//n,p)
        a=nmod_poly([L%p]+[(L//k)%p for k in range(1,n+1)],p)
        x=r; w=1; j=0; contacts=[]
        for k in range(1,n):
            if k%q:
                y=int(a(x))
                if not y:
                    contacts.append(x)
                j=(j*y+w)%p
                w=w*y%p
            x=x*r%p
        assert x==1
        assert (w,j)==(W%p,J%p)
        print('independent split:',p,w,j,contacts,flush=True)

def quadratic_control(E,c,W,J):
    assert E.d==6
    v=E.jmul(E.jmul(c,E.tr(c,2)),E.tr(c,4))
    assert all(all(w[k]==w[k%2] for k in range(6)) for w in v)
    def power(w):
        return -w[1],w[0]-w[1]
    a,b=power(v[0]); c,d=power(v[1])
    # In the integral basis 1, eta, eta^2 = -eta-20.
    z=Periods(E.q,2).table[0][0]
    t,n=z[0]-z[1],z[1]
    assert (t,n)==(-1,20)
    assert a*a+t*a*b+n*b*b==W
    assert 2*a*c+t*(a*d+b*c)+2*n*b*d==J
    assert W.gcd(b*c-a*d)==1
    print('quadratic terminal control: same W and J, area coprime',flush=True)

def run_large(path,emit,quadratic):
    q=79; d=6; t=monotonic()
    assert sha256(path.read_bytes()).hexdigest()==CHECKPOINT_SHA
    with path.open('rb') as f:
        assert get(f)==q
        pair=tuple(fmpz_poly([get(f) for _ in range(get(f))]) for _ in range(2))
        assert not f.read(1)
    E,c=descend(q,d,pair)
    print('period descent seconds:',round(monotonic()-t,3),
          'max coordinate bits:',max(v.bit_length() for w in c for v in w),flush=True)
    if emit:
        with (emit/'period-6.bin').open('xb') as f:
            put(f,q); put(f,d)
            for v in c:
                for s in v:
                    put(f,s)
    W,J=E.norm(c)
    assert (W.bit_length(),J.bit_length())==(55442837,55433852)
    G=W.gcd(J)
    assert G==1
    assert W%137303==0 and (W//137303)%137303!=0
    assert not (W//137303).is_square()
    print('UPPER COLLISION CONTENT:',G,
          'odd witness 137303 and a distinct odd prime:',
          not (W//137303).is_square(),
          'seconds:',round(monotonic()-t,3),flush=True)
    if emit:
        with (emit/'scalars-6.bin').open('xb') as f:
            for z in (q,W,J,G):
                put(f,z)
    check_split(q,W,J)
    if quadratic:
        quadratic_control(E,c,W,J)

if __name__=='__main__':
    args=ArgumentParser()
    args.add_argument('--checkpoint',type=Path)
    args.add_argument('--emit',type=Path,help='existing directory for optional binary outputs')
    args.add_argument('--quadratic-control',action='store_true')
    opt=args.parse_args()
    for q in (3,5,7,11,13,19,31):
        assert check_small(q,0)==1
    for shift in (22656,22737):
        assert check_small(5,shift)==151
    print('seven actual and two deformation controls passed',flush=True)
    if opt.checkpoint:
        run_large(opt.checkpoint,opt.emit,opt.quadratic_control)
