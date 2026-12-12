"""Cross-fibre resultant modulo the certified conductor-79 lower norm."""
from argparse import ArgumentParser
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from math import isqrt,lcm
import json
from time import monotonic
from tempfile import TemporaryDirectory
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


def fibre(q,S,y,omega,rows,tame,bundle=None,seed=None,on_product=None):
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
    def square2(a):
        u,v=a
        return mul(u-v,u+v),mul(v,2*u-v)
    def cube(a):return mul2(a,square2(a))
    def c3(a):return -a[1],a[0]-a[1]
    def quadratic(u,v):return mul(u-v,u-v)+mul(u,v)
    def tame_product(rows):
        A=[ctx([int(x)%M for x in row]) for row in rows]
        if tame==1:
            B=A[0]
        elif tame==3:
            B=quadratic(A[0]-A[2],A[1]-A[2])
        else:
            assert tame in (0,9)
            a,b,c=[(A[j]-A[j+6],A[j+3]-A[j+6]) for j in range(3)]
            u=c3(mul2(mul2(a,b),c))
            U,V=sub2(add2(add2(cube(a),c3(cube(b))),c3(c3(cube(c)))),(3*u[0],3*u[1]))
            B=quadratic(U,V)
            if tame==0:
                c0,c1,c2=[A[j]+A[j+3]+A[j+6] for j in range(3)]
                B=mul(mul(B,c0+c1+c2),quadratic(c0-c2,c1-c2))
        return B
    if bundle is None:
        B=tame_product(rows)
    else:
        B=None if seed is None else ctx(seed)
        for i,r in enumerate(bundle,1):
            a=tame_product(r)
            B=a if B is None else mul(B,a)
            if on_product is not None:on_product(i,B)
        assert B is not None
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


def phase_transport(q,S,R,k,rows):
    M=2*S
    ctx=fmpz_mod_ctx(M)
    y=ctx(int(R+S if R%2==0 else R))
    powers=[ctx(1)]
    for j in range(1,q):powers.append(powers[-1]*y)
    out=[]
    for row in rows:
        a=[0]*q
        for r,c in enumerate(row):
            h,i=divmod(r*k,q)
            a[i]=fmpz(int(ctx(int(c))*powers[h]))
        out.append(a)
    return out


def base_powers(q,S,R):
    res=fmpz_mod_ctx(2*S)
    z=res(int(R+S if R%2==0 else R))
    yp=[res(1)]
    for j in range(1,q):yp.append(yp[-1]*z)
    return [fmpz(int(a)) for a in yp]


def eval_transported(q,S,k,table,powers):
    """Fuse the phase monomial with the original small-denominator sums."""
    M=2*S
    result=[]
    for f in table:
        row=[None]*q
        for r,(scale,vals) in enumerate(f):
            h,i=divmod(k*r,q)
            v=sum((c*powers[(k*j+h)%q] for j,c in enumerate(vals) if c),fmpz(0))
            row[i]=((v%M)*scale)%M
        result.append(row)
    return result


def checkpoint_io(where,q,S,R,t,rot):
    path=Path(where)
    size=((2*S).bit_length()+7)//8
    def word(x):return int(x).to_bytes(size,'big')
    base={'format':1,'q':q,'tame':t,'rotation':rot,'word':size,
          'coordinate_sha256':sha256(word(S)+word(R)).hexdigest()}
    def read():
        with path.open('rb') as src:
            h=json.loads(src.readline())
            count=h.pop('done')
            digest=h.pop('data_sha256')
            assert h==base and 0<count<=len(rot)
            coeffs=[src.read(size) for _ in range(q)]
            assert all(len(w)==size for w in coeffs) and not src.read(1)
            assert sha256(b''.join(coeffs)).hexdigest()==digest
            return count,[int.from_bytes(w,'big') for w in coeffs]
    def save(count,B):
        tmp=path.with_name(path.name+'.tmp')
        values=[word(B[j]) for j in range(q)]
        h=dict(base,done=count,data_sha256=sha256(b''.join(values)).hexdigest())
        with tmp.open('wb') as dst:
            dst.write(json.dumps(h,separators=(',',':')).encode()+b'\n')
            dst.writelines(values)
        tmp.replace(path)
    return read,save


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
        for t in (0,1,3,9):
            F=[[((j+5)*(h+8)**2+3*j*h+1)%S for h in range(q*q)] for j in range(t or 9)]
            got=fibre(q,S,y,omega,evaluate(q,S,y,F),t)
            for p,theta in ((p1,theta1),(p2,theta2)):
                Z=nmod_poly([0,1],p)
                T={0:Z**9-1,1:Z-1,3:Z**2+Z+1,9:Z**6+Z**3+1}[t]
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
    for t in (0,1,3,9):
        table=prepare_harmonic_rows(136,q,L,t or 9)
        independent=1
        rows=[]
        for k in (1,2,4):
            y=pow(omega,k,S)
            a=eval_factored(q,S,y,table)
            independent=independent*fibre(q,S,y,omega,a,t)%S
            transported=phase_transport(q,S,omega,k,a)
            assert transported==eval_transported(q,S,k,table,base_powers(q,S,omega))
            rows.append(transported)
        assert fibre(q,S,omega,omega,None,t,bundle=rows)==independent
    with TemporaryDirectory() as d:
        path=Path(d)/'small.bin'
        read,save=checkpoint_io(path,q,S,omega,t,[1,2,4])
        first=lambda i,B:save(i,B)
        fibre(q,S,omega,omega,None,t,bundle=rows[:1],on_product=first)
        done,seed=read()
        assert done==1
        assert fibre(q,S,omega,omega,None,t,bundle=rows[done:],seed=seed)==independent
    print('24 independent lifted tame-resultant controls; nine row-factor, four phase-bundle and one atomic resume checks',flush=True)

def actual_field_controls():
    q,p,n=79,112339,56169
    assert p==2*n+1 and all(p%d for d in range(2,isqrt(p)+1))
    x=pow(4,9,p)
    y=pow(x,q,p)
    z=pow(4,q*q,p)
    assert pow(x,q*q,p)==1 and y!=1 and pow(z,9,p)==1 and pow(z,3,p)!=1
    L=fmpz(lcm(*range(1,n+1)))
    Lp=int(L%p)
    A=nmod_poly([Lp]+[Lp*pow(j,-1,p)%p for j in range(1,n+1)],p)
    S,R=fmpz(p),fmpz(y)
    table=prepare_harmonic_rows(n,q,L,9)
    groups=[]
    target=1
    for k in (1,78):
        block=eval_factored(q,S,pow(R,k,S),table)
        got=fibre(q,S,pow(R,k,S),R,block,0)
        expected=1
        for i in range(q):
            u=pow(x,k+q*i,p)
            for j in range(9):
                expected=expected*int(A(u*pow(z,j,p)%p))%p
        assert got==expected
        target=target*expected%p
        transported=phase_transport(q,S,R,k,block)
        assert transported==eval_transported(q,S,k,table,base_powers(q,S,R))
        groups.append(transported)
    assert fibre(q,S,R,R,None,0,bundle=groups)==target
    print('actual 56169 coefficients checked by 1422 direct roots over F_112339',flush=True)


if __name__=='__main__':
    cli=ArgumentParser()
    cli.add_argument('--dependency')
    cli.add_argument('--cache')
    cli.add_argument('--expect-square',action='store_true')
    cli.add_argument('--bundle',action='store_true',help='one gcd across all specified rotations')
    cli.add_argument('--checkpoint',help='resume a bundle; not part of a fresh independent replay')
    cli.add_argument('--stop-after',type=int,help='checkpoint this many new phases and stop before the final norm')
    cli.add_argument('--tame',type=int,nargs='+',choices=(0,1,3,9),default=[1,3,9],
                     help='0 means the combined orders 1, 3 and 9 in one wild norm')
    cli.add_argument('--rotation',type=int,nargs='+',default=[1,78])
    args=cli.parse_args()
    assert len(set(args.rotation))==len(args.rotation)
    assert not args.checkpoint or (args.bundle and len(args.tame)==1)
    assert args.stop_after is None or (args.checkpoint and args.stop_after>0)
    controls()
    actual_field_controls()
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
            F=prepare_harmonic_rows(m.N,m.D,L,t or 9)
            if args.bundle:
                for k in args.rotation:assert 0<k<m.D
                tick=monotonic()
                done,seed=0,None
                if args.checkpoint:
                    read,save=checkpoint_io(args.checkpoint,m.D,S,R,t,args.rotation)
                    if Path(args.checkpoint).exists():done,seed=read()
                powers=base_powers(m.D,S,R)
                def rows():
                    for k in args.rotation[done:]:
                        yield eval_transported(m.D,S,k,F,powers)
                        print('bundled tame norm',t,k,round(monotonic()-tick,2),flush=True)
                def record(i,B):
                    count=done+i
                    if args.checkpoint:save(count,B)
                    if args.stop_after==i and count<len(args.rotation):
                        print('checkpointed phases',count,'of',len(args.rotation),flush=True)
                        raise SystemExit(0)
                norm=fibre(m.D,S,R,R,None,t,bundle=rows(),seed=seed,on_product=record)
                g=S.gcd(norm)
                print('bundle gcd',t,args.rotation,'bits',g.bit_length(),'square',g.is_square(),flush=True)
                if args.expect_square:assert g.is_square()
                continue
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
