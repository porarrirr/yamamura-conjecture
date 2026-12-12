"""Cross-fibre resultant modulo the certified conductor-79 lower norm."""
from argparse import ArgumentParser
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from math import lcm
from time import monotonic
from flint import fmpz, fmpz_poly, fmpz_mod_ctx, fmpz_mod_poly_ctx, nmod_poly


DEPENDENCY_SHA='57dd2446d06a19e28499ba118a6bce09fb9ba69f29137d752fd532c8a267a5b1'

def dependency(path):
    assert sha256(Path(path).read_bytes()).hexdigest()==DEPENDENCY_SHA
    spec=spec_from_file_location('forced_companion_isolation',path)
    m=module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def data(m):
    print('forming lower norm/cofactor',flush=True)
    L,A=m.coefficients()
    W=m.norm(A)
    j,jx=m.trace_numerators(L,A,W)
    S=W//(m.ANCHOR*m.P)
    assert W==S*m.ANCHOR*m.P and S.gcd(fmpz(m.ANCHOR*m.P))==1
    assert W.gcd(j)==1 and S%2==1
    R=(jx*pow(j,-1,W))%W
    assert R%m.ANCHOR==1054 and R%m.P==m.ROOT
    assert pow(R,m.D,W)==1 and W.gcd(R-1)==1
    assert int(fmpz_mod_poly_ctx(2*W)(A)(int(R)))%W==0
    assert not S.is_square()
    return L,S,R%S


def fibre(q,S,y,omega,rows,tame):
    """Use mod 2S with odd lifts; there are no inversions in this norm."""
    M=2*S
    y=fmpz(y)%S; omega=fmpz(omega)%S
    y+=S if y%2==0 else 0
    omega+=S if omega%2==0 else 0
    ctx=fmpz_mod_poly_ctx(M)
    res=fmpz_mod_ctx(M)
    def mul(a,b):
        def lift(c):
            vals=[fmpz(int(x)) for x in c]
            return fmpz_poly([x-M if x>S else x for x in vals])
        U=lift(a)
        V=U if a is b else lift(b)
        h=U*V
        low=[int((h[i]+y*(h[i+q]%M))%M) for i in range(q)]
        return ctx(low)
    def add2(a,b):return a[0]+b[0],a[1]+b[1]
    def sub2(a,b):return a[0]-b[0],a[1]-b[1]
    def mul2(a,b):
        u,v=mul(a[0],b[0]),mul(a[1],b[1])
        w=mul(a[0]+a[1],b[0]+b[1])
        return u-v,w-u-2*v
    def cube(a):return mul2(a,mul2(a,a))
    def c3(a):return -a[1],a[0]-a[1]
    def quadratic(u,v):return mul(u,u)-mul(u,v)+mul(v,v)
    A=[ctx([int(x)%M for x in row]) for row in rows]
    if tame==1:
        B=A[0]
    elif tame==3:
        B=quadratic(A[0]-A[2],A[1]-A[2])
    else:
        assert tame==9
        a,b,c=[(A[j]-A[j+6],A[j+3]-A[j+6]) for j in range(3)]
        u=c3(mul2(mul2(a,b),c))
        U,V=sub2(add2(add2(cube(a),c3(cube(b))),c3(c3(cube(c)))),(3*u[0],3*u[1]))
        B=quadratic(U,V)
    w=res(omega)
    pows=[res(1)]
    for j in range(1,q):pows.append(pows[-1]*w)
    def twist(a,r):
        return ctx([int(res(int(z))*pows[(r*j)%q]) for j,z in enumerate(a)])
    def segment(k):
        if k==1:return B
        a=segment(k//2)
        c=mul(a,twist(a,k//2))
        return mul(c,twist(B,k-1)) if k%2 else c
    norm=segment(q)
    assert all(int(norm[j])%S==0 for j in range(1,q))
    return fmpz(int(norm[0]))%S


def folds(n,q,L,tame):
    A=[ [fmpz(0)]*(q*q) for _ in range(tame)]
    A[0][0]=L
    for j in range(1,n+1):A[j%tame][j%(q*q)]+=L//j
    return A


def evaluate(q,S,y,A):
    """Collapse q-power blocks at y. Coefficients are exact before reducing."""
    R=fmpz_mod_ctx(2*S)
    z=R(int(y+S if y%2==0 else y))
    yp=[R(1)]
    for k in range(1,q):yp.append(yp[-1]*z)
    powers=[fmpz(int(v)) for v in yp]
    out=[]
    for ar in A:
        row=[]
        for r in range(q):
            v=fmpz(0)
            for k in range(q):
                if ar[r+q*k]:v+=powers[k]*ar[r+q*k]
            row.append(v%(2*S))
        out.append(row)
    return out


def prepare_harmonic_rows(n,q,L,tame):
    """Extract each progression's small common denominator before evaluation."""
    groups=[[[] for _ in range(q)] for _ in range(tame)]
    for j in range(1,n+1):
        groups[j%tame][j%q].append((j//q%q,j))
    ans=[]
    for j,g in enumerate(groups):
        row=[]
        for r,terms in enumerate(g):
            ell=fmpz(lcm(*(d for _,d in terms)))
            C=[fmpz(0)]*q
            if j==0 and r==0:C[0]=ell
            for k,d in terms:C[k]+=ell//d
            assert L%ell==0
            row.append((L//ell,C))
        ans.append(row)
    return ans


def eval_factored(q,S,y,table):
    M=2*S
    R=fmpz_mod_ctx(M)
    z=R(int(y+S if y%2==0 else y))
    yp=[R(1)]
    for k in range(1,q):yp.append(yp[-1]*z)
    powers=[fmpz(int(z)) for z in yp]
    return [[((sum((c*b for c,b in zip(row,powers) if c),fmpz(0))%M)*scale)%M
             for scale,row in ar] for ar in table]


def controls():
    q,p1,p2=5,101,151
    S=fmpz(p1*p2)
    def primitive25(p):
        return next(z for z in range(2,p) if pow(z,25,p)==1 and pow(z,5,p)!=1)
    def crt(a,b):
        return (a+p1*((b-a)*pow(p1,-1,p2)%p2))%S
    theta1,theta2=(primitive25(p) for p in (p1,p2))
    omega=crt(pow(theta1,q,p1),pow(theta2,q,p2))
    for k in (1,2,4):
        y=pow(omega,k,S)
        for t in (1,3,9):
            F=[[((j+5)*(h+8)**2+3*j*h+1)%S for h in range(q*q)] for j in range(t)]
            got=fibre(q,S,y,omega,evaluate(q,S,y,F),t)
            for p,theta in ((p1,theta1),(p2,theta2)):
                Z=nmod_poly([0,1],p)
                T={1:Z-1,3:Z**2+Z+1,9:Z**6+Z**3+1}[t]
                expected=1
                for z in [pow(theta,k+q*i,p) for i in range(q)]:
                    expected=expected*int(T.resultant(nmod_poly(
                        [int(nmod_poly(row,p)(z)) for row in F],p)))%p
                assert got%p==expected
    L=fmpz(lcm(*range(1,137)))
    for k in (1,2,4):
        y=pow(omega,k,S)
        for t in (1,3,9):
            a=evaluate(q,S,y,folds(136,q,L,t))
            b=eval_factored(q,S,y,prepare_harmonic_rows(136,q,L,t))
            assert a==b
    print('18 independent lifted tame-resultant controls over two CRT factors; nine row-factor checks',flush=True)


if __name__=='__main__':
    cli=ArgumentParser()
    cli.add_argument('--dependency')
    cli.add_argument('--cache')
    cli.add_argument('--expect-square',action='store_true')
    cli.add_argument('--tame',type=int,nargs='+',default=[1,3,9])
    cli.add_argument('--rotation',type=int,nargs='+',default=[1,78])
    args=cli.parse_args()
    controls()
    if not args.dependency:raise SystemExit(0)
    else:
        m=dependency(args.dependency)
        start=monotonic()
        if args.cache and Path(args.cache).exists():
            # A convenience for repeat experiments; omit for independent replay.
            L,S,R=[fmpz(int(s,16)) for s in Path(args.cache).read_text().splitlines()]
        else:
            L,S,R=data(m)
            if args.cache:Path(args.cache).write_text('\n'.join(hex(int(x)) for x in (L,S,R)))
        print('root coordinate ready',S.bit_length(),round(monotonic()-start,2),flush=True)
        for t in args.tame:
            F=prepare_harmonic_rows(m.N,m.D,L,t)
            for k in args.rotation:
                assert 0<k<m.D
                tick=monotonic()
                y=pow(R,k,S)
                rows=eval_factored(m.D,S,y,F)
                print('evaluated',t,k,round(monotonic()-tick,2),flush=True)
                norm=fibre(m.D,S,y,R,rows,t)
                g=S.gcd(norm)
                print('fibre gcd',t,k,'bits',g.bit_length(),round(monotonic()-tick,2),
                      'gcd',str(g) if g.bit_length()<128 else 'large', 'square',g.is_square(),flush=True)
                if args.expect_square:assert g.is_square()
