from math import lcm, gcd, isqrt
import sys,time

def conv(a,b,N):
    C=N*max(map(abs,a))*max(map(abs,b))
    if not C:return [0]*N
    w=(C.bit_length()+9)//8
    def pack(x):
        A=max(map(abs,x)); bias=int.from_bytes(A.to_bytes(w,'little')*N,'little')
        return int.from_bytes(b''.join((v+A).to_bytes(w,'little') for v in x),'little')-bias
    bias=int.from_bytes(C.to_bytes(w,'little')*(2*N-1),'little')
    raw=(pack(a)*pack(b)+bias).to_bytes(w*(2*N-1),'little')
    v=[int.from_bytes(raw[i*w:(i+1)*w],'little')-C for i in range(2*N-1)]
    return [v[i]+(v[i+N] if i+N<len(v) else 0) for i in range(N)]

def reduce_phi(a,q):
    N=len(a); h=N//q
    return [a[i]-a[(q-1)*h+i%h] if i<(q-1)*h else 0 for i in range(N)]

def norm(a,q):
    N=len(a)
    if N==q:
        out=[1]+[0]*(q-1)
        for j in range(1,q):
            b=[0]*q
            for k,c in enumerate(a): b[j*k%q]=c
            out=reduce_phi(conv(out,b,q),q)
        assert not any(out[1:]);return out[0]
    h=N//q; a=reduce_phi(a,q)
    power=[1]+[0]*(N-1); traces=[]
    for k in range(1,q+1):
        power=reduce_phi(conv(power,a,N),q)
        traces.append([q*power[q*i] for i in range(h)])
    e=[[1]+[0]*(h-1)]
    for k in range(1,q+1):
        acc=[0]*h
        for j in range(1,k+1):
            v=conv(e[k-j],traces[j-1],h)
            for i,c in enumerate(v):acc[i]+=(-1)**(j-1)*c
        acc=reduce_phi(acc,q)
        assert all(c%k==0 for c in acc)
        e.append([c//k for c in acc])
    return norm(e[q],q)

def strip(x,L):
    assert x>0
    while (g:=gcd(x,L))>1:x//=g
    return x

def coeff(n,N,L,step=1,r=None):
    a=[0]*N
    if r is None or r==0:a[0]=L
    if r is None:
        for k in range(1,n+1):a[k%N]+=L//k
    else:
        for k in range(r or step,n+1,step):a[(k//step)%N]+=L//k
    return a

def audit(q,a):
    n=q**a;L=lcm(*range(1,n+1)); S=[]
    for t in range(1,a+1):
        now=time.monotonic(); R=norm(coeff(n,q**t,L),q);assert R>0
        s=strip(R,L);S.append(s)
        print(n,t,s.bit_length(),isqrt(s)**2!=s,'seconds',round(time.monotonic()-now,3),flush=True)
    print('private',n,all(gcd(x,y)==1 for i,x in enumerate(S) for y in S[:i]),flush=True)
    assert all(gcd(x,y)==1 for i,x in enumerate(S) for y in S[:i]); assert all(isqrt(x)**2!=x for x in S)
    for t in range(a//2+1,a):
        step=q**(a-t);N=q**t
        x=norm(coeff(n,N,L,step,0),q);y=norm(coeff(n,N,L,step,1),q)
        g=strip(gcd(x,y),L);print('block',n,t,g.bit_length(),g==1,flush=True);assert g==1

def controls():
    import random,sympy as sp
    rng=random.Random(431);X=sp.Symbol('X'); count=0
    for q,a in [(3,1),(3,2),(3,3),(5,1),(5,2),(7,1),(7,2),(11,1)]:
        N=q**a;phi=sp.cyclotomic_poly(N,X)
        for _ in range(4):
            v=[rng.randrange(-10,11) for i in range(N)]; w=[rng.randrange(-10,11) for i in range(N)]
            assert conv(v,w,N)==[sum(v[j]*w[(i-j)%N] for j in range(N)) for i in range(N)]
            p=sum(c*X**i for i,c in enumerate(v));assert norm(v,q)==int(sp.resultant(phi,p,X));count+=1
    print('controls',count,flush=True)
if __name__=='__main__':
    controls()
    for arg in sys.argv[1:]:audit(*map(int,arg.split(',')))
