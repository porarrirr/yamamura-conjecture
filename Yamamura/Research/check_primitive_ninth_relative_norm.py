"""Direct primitive ninth-root norm and jet over the 3-free lower conductor."""
from argparse import ArgumentParser
from pathlib import Path
from time import monotonic
from random import Random
from tempfile import TemporaryDirectory
import resource
from flint import fmpz_poly as Z
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location

T = None

def load_tensor(path):
    assert sha256(path.read_bytes()).hexdigest() == (
        "3aeb4b281f2195439d982e22b2e7f333afeb312ea118f28ef8ff38ecaef9ed30")
    spec = spec_from_file_location("tensor", path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def primitive(m,rows,parts):
    assert m%3 and len(rows)==9
    R=T.tensor(m); a=pow(9,-1,m) if m>1 else 0
    B=[R.reduce(T.rotate(u,a*i,m)) for i,u in enumerate(rows)]
    U,V,W=((R.reduce(B[i]-B[i+6]),R.reduce(B[i+3]-B[i+6])) for i in range(3))
    def mul(a,b):return R.reduce_cyclic(R.conv(a,b))
    def plus(P,Q):return tuple(R.reduce(x+y) for x,y in zip(P,Q))
    def scale(P,c):return tuple(c*x for x in P)
    def shift(P): return (-P[1], R.reduce(P[0]-P[1]))
    def prod(P,Q):
        x,y=P;z,w=Q
        u=mul(x,z);v=mul(y,w)
        return R.reduce(u-v),R.reduce(mul(x+y,z+w)-u-2*v)
    def stage(key,fn):
        f=parts/(key+'.tensor'); t=monotonic()
        if f.exists():
            d,B=T.read_record(f);assert d==m and len(B)==2
        else:
            B=fn();T.write_record(f,m,B)
        print(key,round(monotonic()-t,3),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        return B
    parts.mkdir(parents=True,exist_ok=True)
    U2=stage('u2',lambda:prod(U,U))
    Q=stage('eta-vw',lambda:shift(prod(V,W)))
    J=scale(plus(U2,scale(Q,-1)),3)
    K=stage('u-cubic',lambda:prod(U,plus(U2,scale(Q,-3))))
    del U2,Q
    H=stage('v-cubic',lambda:shift(prod(stage('v2',lambda:prod(V,V)),V)))
    K=plus(K,H);del H
    H=stage('w-cubic',lambda:shift(shift(prod(stage('w2',lambda:prod(W,W)),W))))
    x,y=plus(K,H);z,w=J
    V=R.reduce(mul(x,x-y)+mul(y,y))
    D=R.reduce(mul(2*x-y,z)+mul(2*y-x,w))
    return V,D

if __name__=='__main__':
    p=ArgumentParser(__doc__)
    p.add_argument('tensor_helper',type=Path)
    p.add_argument('--n',type=int);p.add_argument('--m',type=int)
    p.add_argument('--parts',type=Path);p.add_argument('--output',type=Path)
    args=p.parse_args()
    T=load_tensor(args.tensor_helper)
    if args.n is None:
        r=Random(9)
        for m in (1,5,7,11,25,49):
            d=m*9
            for i in range(5):
                A=Z([r.randrange(-100,100) for _ in range(d)])
                rows=[Z(A.coeffs()[j::9]) for j in range(9)]
                B=T.tensor(d).descend((T.tensor(d).reduce(A),Z([1])),3)
                E=T.tensor(3*m).descend(B,3)
                with TemporaryDirectory() as prefix:
                    P=Path(prefix)
                    assert primitive(m,rows,P)==E and primitive(m,rows,P)==E
        print("30 exact primitive-ninth norm/jet and restart comparisons")
    else:
        assert args.m and args.parts and args.output and args.n%(9*args.m)==0
        r=T.harmonic_sections(args.n,9*args.m,9)
        V=primitive(args.m,r,args.parts)
        T.write_record(args.output,args.m,V)
