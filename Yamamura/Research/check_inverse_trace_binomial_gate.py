"""All-residue-degree reciprocal trace transport, exact mod p²."""
from functools import lru_cache
from math import comb
from flint import nmod_poly
from sympy import primerange


@lru_cache(maxsize=None)
def E_poly(p):
    h=(p-1)//2
    q=[0]*h
    for j in range(1,h+1):
        a,b=divmod(comb(p-j,j),p-j)
        assert b==0
        q[h-j]=a
    return q


class A:
    def __init__(self,p,fac,k=2):
        self.p=p
        self.M=p**k
        self.k=k
        self.f=fac.degree()
        self.qt=nmod_poly(list(map(int,fac.coeffs())),self.M)
        self.one=self.C(1)
        self.inv_exp=(p**self.f-1)*p**(k-1)-1

    def C(self,c):
        return nmod_poly([c%self.M],self.M)

    def power(self,a,e):
        if e<0:
            a=a.pow_mod(self.inv_exp,self.qt)
            e=-e
        return a.pow_mod(e,self.qt)

    def mul(self,a,b):
        return (a*b)%self.qt

    def poly(self,cs,x):
        a=self.C(0)
        for v in reversed(cs):
            a=self.mul(a,x)+self.C(v)
        return a

    def H(self,start,stop,r,x):
        if start>stop:return self.C(0)
        a=self.poly([pow(j,-r,self.M) for j in range(start,stop+1)],x)
        return self.mul(a,self.power(x,start))

    def mod1(self,a):
        return nmod_poly(list(map(int,a.coeffs())),self.p)

    def quotient(self,a):
        data=list(map(int,a.coeffs()))
        assert all(c%self.p==0 for c in data)
        return self.mod1(nmod_poly([c//self.p for c in data],self.p))

    def log_poly(self,x,xi):
        p=self.p
        M=self.M
        Y=x+xi-self.C(2)
        Q=self.poly(E_poly(p),Y)
        H=self.power(Y,(p-1)//2)
        E=H+p*Q
        lam=self.mul(Q,self.power(E,-1))
        L=lam+p*pow(2,-1,M)*self.power(lam,2)
        # Check the exact polynomial quotient against the binomial definition.
        direct=self.mul(self.power(self.one-x,p),self.power(self.one-self.power(x,p),-1))
        assert self.mul(H,self.power(E,-1))==direct
        # Independent known order of the finite central-binomial series.
        Yinv=self.power(Y,-1)
        poly=[0]+[((-1)**(j+1)*comb(2*j,j)*pow(2*j,-1,p))%p
                   for j in range(1,(p+1)//2)]
        assert self.mod1(self.poly(poly,Yinv))==self.mod1(lam)
        return L,lam


def pair_check(p,n,fac,d):
    a=A(p,fac)
    x=nmod_poly([0,1],a.M).pow_mod(p**a.f,a.qt)
    xi=a.power(x,-1)
    assert a.power(x,d)==a.one and d>1
    z=a.power(x,(n+1)//2)
    zi=a.power(z,-1)
    Lx,lam=a.log_poly(x,xi)
    Lz,_=a.log_poly(z,zi)
    Lm,_=a.log_poly(-z,-zi)
    w=a.power(z,-p)
    wi=a.power(w,-1)
    t=w+wi
    h=(p-1)//2
    def complement(x):
        return a.H(h+1,n,1,x) if n>=h else -a.H(n+1,h,1,x)
    D=t+a.mul(t-a.C(2),Lz)+a.mul(t+a.C(2),Lm)
    D+=a.mul(w,complement(x))+a.mul(wi,complement(xi))
    w2=a.power(w,2); wi2=a.power(wi,2)
    t2=w2+wi2
    g=p-n
    E=t2+a.mul(t2-a.C(2),Lx)
    E+=a.H(1,g-1,1,x)+a.H(1,g-1,1,xi)
    E+=p*(a.H(1,g-1,2,x)+a.H(1,g-1,2,xi))
    F=a.one+a.H(1,n,1,x)
    Fi=a.one+a.H(1,n,1,xi)
    assert D==a.mul(w,F)+a.mul(wi,Fi)
    assert E==a.mul(w2,F)+a.mul(wi2,Fi)
    assert F==a.mul(E-a.mul(wi,D),a.power(w2-a.one,-1))
    assert Fi==a.mul(E-a.mul(w,D),a.power(wi2-a.one,-1))

    S=a.power(x,p)
    U=a.mul(a.one+a.mul(S,a.H(1,g-1,1,xi)),a.power(a.one-S,-1))
    assert a.mod1(F).is_zero()==a.mod1(lam+U).is_zero()
    H=a.H(1,g-1,1,x); Hi=a.H(1,g-1,1,xi)
    J=a.one+H+a.mul(S,a.one+Hi)
    Si=a.power(S,-1)
    Cg=S+Si
    Z=Cg-a.C(2)+H+Hi-a.mul(S,Hi)-a.mul(Si,H)
    Y=x+xi-a.C(2)
    lift_gate=a.power(Y,p)-(Cg-a.C(2))-p*Z
    both=a.mod1(F).is_zero() and a.mod1(Fi).is_zero()
    assert both==(a.mod1(J).is_zero() and lift_gate.is_zero())
    if a.f%2==0 and a.power(x,p**(a.f//2))==xi:
        e=a.f//2
        assert a.mod1(a.power(lam,p**e))==a.mod1(lam)
        # The field trace of lam uses automorphisms, not p-th powers
        # of its lift; recompute lam at each torsion conjugate.
        norm=a.one
        s=a.C(0)
        xx=x
        for j in range(e):
            norm=a.mul(norm,xx+a.power(xx,-1)-a.C(2))
            _,l=a.log_poly(xx,a.power(xx,-1))
            s+=l
            xx=a.power(xx,p)
        norm0=int(norm[0]); assert norm.degree()==0
        fermat=(pow(norm0,p-1,p*p)-1)//p
        assert a.mod1(s)==a.mod1(a.C(-fermat*pow(2,-1,p)))
        # Descent of the first short gate, verified independently.
        Uj=a.mul(a.one+a.mul(a.power(S,-1),a.H(1,g-1,1,x)),a.power(a.one-a.power(S,-1),-1))
        assert a.mod1(J).is_zero()==a.mod1(U-Uj).is_zero()
        return e,a.mod1(J).is_zero(),a.mod1(F).is_zero()
    return 0,False,a.mod1(F).is_zero()



def cyclic_trace(n,p):
    T=nmod_poly([0,1],p)
    C=[nmod_poly([2],p),T]
    for _ in range(2,n+1):
        C.append(T*C[-1]-C[-2])
    return C


def polynomial_gate(n,p):
    """Paired roots in the trace line, using no p² coefficients."""
    g=p-n
    v=g//2
    C=cyclic_trace(max(n,g),p)
    B=nmod_poly([1],p)+sum(C[1:(n+1)//2],nmod_poly([],p))
    S=C[v]+nmod_poly([2*pow(v,-1,p)],p)
    for j in range(1,v):
        S+=(pow(v+j,-1,p)+pow(v-j,-1,p))*C[j]
    H=B.gcd(S)
    if H.degree()<=0:
        return H,0
    T=C[1]
    Y=T-nmod_poly([2],p)
    Z=C[g]-nmod_poly([2],p)
    for j in range(1,g):
        Z+=(pow(j,-1,p)-pow(g-j,-1,p))*C[j]
    Q=nmod_poly(E_poly(p),p).compose_mod(Y,H)
    G=H.gcd(-2*Y.pow_mod((p+1)//2,H)*Q-Z)
    return G,H.degree()


def pair_direct_degree(n,p):
    F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    S=nmod_poly([1]*n,p)
    D=F.gcd(S)
    R=nmod_poly(list(reversed(D.coeffs())),p)
    return D.gcd(R).degree()//2


def order_x(f,p,n):
    x=nmod_poly([0,1],p)
    return next(d for d in range(1,n+1) if n%d==0 and x.pow_mod(d,f).is_one())


def main():
    reps={};mid={}; gates=[]; polys=before=after=0
    for n in range(3,47,2):
        for p in primerange(n+2,n+46):
            G,m=polynomial_gate(n,p)
            assert G.degree()==pair_direct_degree(n,p)
            polys+=1;before+=m;after+=G.degree()
            S=nmod_poly([1]*n,p)
            for f,_ in S.factor()[1]:
                if f.degree()>8:continue
                d=order_x(f,p,n)
                e,j,real=pair_check(p,n,f,d)
                reps[f.degree()]=reps.get(f.degree(),0)+1
                if e:
                    mid[e]=mid.get(e,0)+1
                    if j:gates.append((n,p,d,e,real))
    assert 0 not in reps and max(mid)>=3
    print("pair comparisons by Frobenius degree:",sorted(reps.items()))
    print("midpoint norm/trace comparisons:",sorted(mid.items()))
    print("short gate positives in the near-degree panel:",gates[:20])
    print("pure polynomial gates, short-gcd trace degree, surviving trace degree:",polys,before,after)


def midpoint_control():
    p,n,d=31,13,13
    f=nmod_poly([1,22,27,22,1],p)
    a=A(p,f,1)
    x=nmod_poly([0,1],p)
    xi=a.power(x,-1)
    S,Si=a.power(x,p),a.power(xi,p)
    F,Fi=a.one+a.H(1,n,1,x),a.one+a.H(1,n,1,xi)
    V=a.mul(F,a.power(a.one-S,-1))+a.mul(Fi,a.power(a.one-Si,-1))
    assert V==nmod_poly([1,8,2,17],p)
    assert V+a.power(V,p)==a.C(0)
    assert F+a.mul(S,Fi)==nmod_poly([18,6,10,13],p)
    assert pair_check(p,n,f,d)==(2,False,False)
    print("actual n=13 p=31: rational trace zero but nonzero midpoint coordinate",V)



def q3_controls():
    n=25
    for p,f,d,want in [(89,[1,80,1],5,54),(199,[1,112,1],25,95)]:
        f=nmod_poly(f,p)
        assert order_x(f,p,n)==d
        assert pair_check(p,n,f,d)==(1,True,False)
        G,deg=polynomial_gate(n,p)
        assert G.is_one() and deg==1
        F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
        S=nmod_poly([1]*n,p)
        assert S.gcd(F).is_one()
        u=n*int(S.resultant(F))%p
        assert u==want and pow(u,(p-1)//2,p)==p-1
        print("actual Q3 n=25, p, short candidate order, full nonsquare unit",p,d,u)

if __name__=="__main__":
    main()
    midpoint_control()
    q3_controls()
