"""Relative norms for the 3^a extensions of the same conductor."""
from math import gcd
from sys import argv
from time import monotonic
from flint import fmpz, fmpz_poly
from check_frobenius_row_cross_cut import N,L,Packet,chart_modulus,original,rel_norm
from check_streamed_wild_cross import streamed_norm


class TowerPacket(Packet):
    def mul(self,a,b):
        if max(a.degree(),b.degree())<=2400:
            return super().mul(a,b)
        w=400 if "--conserve" in argv else 700
        if "--adaptive" in argv and "--conserve" not in argv:
            bits=max(1,a.height_bits(),b.height_bits())
            w=min(max(a.degree(),b.degree())+1,max(400,500_000_000//bits))
        aa,bb=a.coeffs(),b.coeffs()
        v=[0]*self.d
        for j in range(0,len(aa),w):
            x=fmpz_poly(aa[j:j+w])
            for k in range(0,len(bb),w):
                y=fmpz_poly(bb[k:k+w])
                for i,u in enumerate((x*y).coeffs()):
                    v[(j+k+i)%self.d]+=u
        return self.rem(fmpz_poly(v))


def ternary_weight(n,d,k,Q,t=None):
    assert d%3!=0 and k in (1,2) and n%(3**k*d)==0
    R=TowerPacket(d,Q)
    m=3**k
    den=L(n)
    rows=[]
    for j in range(m):
        c=[fmpz(0)]*d
        if j==0:c[0]=den
        for i in range(j or m,n+1,m):
            c[i%d]+=den//i
        rows.append(R.rem(fmpz_poly(c)))
    def add(x,y):return R.rem(x+y)
    def sub(x,y):return R.rem(x-y)
    def norm2(a,b):
        t=R.mul(a,a)
        t=add(t,R.mul(b,b))
        return sub(t,R.mul(a,b))
    if k==1:
        a,b,c=rows
        # omega^2 = -1-omega
        w=norm2(sub(a,c),sub(b,c))
    else:
        def lift(j):return sub(rows[j],rows[j+6]),sub(rows[j+3],rows[j+6])
        a,b,c=[lift(j) for j in range(3)]
        def mul(U,V):
            a,b=U;x,y=V
            f=R.mul(a,x);g=R.mul(b,y)
            h=R.mul(add(a,b),add(x,y))
            return sub(f,g),R.rem(h-f-2*g)
        def cube(x):return mul(mul(x,x),x)
        def om(x):return -x[1],sub(x[0],x[1])
        def op(U,V):return add(U[0],V[0]),add(U[1],V[1])
        T=cube(a)
        if t is not None:print("ternary first cube",round(monotonic()-t,2),flush=True)
        T=op(T,om(cube(b)))
        T=op(T,om(om(cube(c))))
        H=om(mul(mul(a,b),c))
        w=norm2(R.rem(T[0]-3*H[0]),R.rem(T[1]-3*H[1]))
    if t is not None:print("ternary norm completed",m*d,round(monotonic()-t,2),flush=True)
    return w


def ternary(n,d,k,Q,t=None):
    return streamed_norm(d,ternary_weight(n,d,k,Q,t),Q,t)


def controls():
    cnt=0
    for d in [5,7,11,25,49]:
        for k in [1,2]:
            n=(3**k*d)*3
            for Q in [fmpz(19*23*29),fmpz(65537*65539),fmpz(2**91-1)]:
                D=d*3**k
                assert ternary(n,d,k,Q)==rel_norm(D,original(n,D),Q)
                cnt+=1
    print("ternary cross exact controls",cnt,flush=True)


if __name__=="__main__":
    controls()
    ks=[int(s) for s in argv[1:] if s not in ("--adaptive","--conserve")]
    if ks:
        Q=chart_modulus()
        for k in ks:
            t=monotonic()
            W=ternary(N,5929,k,Q,t)
            print("ternary actual cross",3**k*5929,Q.gcd(W).bit_length(),round(monotonic()-t,2),flush=True)
