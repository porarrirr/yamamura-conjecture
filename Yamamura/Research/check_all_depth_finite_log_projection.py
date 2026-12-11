"""All-depth scalar-log inversion projections, exact arithmetic."""
from math import comb, lcm
from functools import lru_cache
from flint import nmod_poly, fmpz_poly
from sympy import primerange


@lru_cache(None)
def euler_moment(r):
    # (S d/dS)^r (1-S)^-1 = E_r(S)/(1-S)^(r+1).
    if r == 0:
        return [1]
    prev = euler_moment(r-1)
    ans = [0]*(len(prev)+1)
    for j,c in enumerate(prev):
        ans[j] += j*c
        ans[j+1] += (r-j)*c
    return ans


class Algebra:
    def __init__(self,p,f,k):
        self.p=p
        self.k=k
        self.M=p**(k+1)
        self.out=p**k
        self.q=nmod_poly([int(c) for c in f.coeffs()],self.M)
        self.d=f.degree()
        self.inv_exponent=(p**self.d-1)*p**k-1
        self.one=self.C(1)

    def C(self,j):
        return nmod_poly([j%self.M],self.M)

    def reduce(self,x):
        return nmod_poly([int(c)%self.out for c in x.coeffs()],self.out)

    def eq(self,x,y):
        return self.reduce(x)==self.reduce(y)

    def pow(self,x,k):
        if k<0:
            x=x.pow_mod(self.inv_exponent,self.q)
            k=-k
        return x.pow_mod(k,self.q)

    def prod(self,x,y):
        return x*y%self.q

    def seq(self,c,x):
        v=self.C(0)
        for j in reversed(c):
            v=self.prod(v,x)+self.C(j)
        return v

    def H(self,k,s,x):
        return self.seq([0]+[pow(j,-s,self.M) for j in range(1,k+1)],x)

    def logq(self,x):
        R=self.prod(self.pow(self.one-x,self.p),
                    self.pow(self.one-self.pow(x,self.p),-1))
        cd=list(map(int,(self.one-R).coeffs()))
        assert all(v%self.p==0 for v in cd)
        b=nmod_poly([v//self.p for v in cd],self.M)
        z=self.C(0)
        for j in range(1,2*self.k+3):
            d=j;r=0
            while d%self.p==0:
                d//=self.p;r+=1
            c=self.p**(j-1-r)*pow(d,-1,self.M)
            z+=c*self.pow(b,j)
        return z

    def projections(self,x):
        p,k=self.p,self.k
        s=self.pow(x,p)
        si=self.pow(s,-1)
        u=self.one-s
        ui=self.pow(u,-1)
        l=self.logq(x)
        proj=self.prod(s+si-self.C(2),l)
        # The projection correction starts at m=2. No L_1 or L_2 is used.
        for m in range(2,k):
            b=self.seq(euler_moment(m)[1:],s)
            C=(-1)**(m+1)*self.prod(b,self.pow(ui,m-1))-self.one
            proj+=p**m*self.prod(C,self.H(p-1,m+1,x))
            # Verify the independent proper binomial-interval coefficient.
            via=self.C(0)
            for j in range(1,m):
                b=self.seq(euler_moment(j)[1:],s)
                via+=(-1)**j*comb(m,j)*self.prod(b,self.pow(ui,j))
            assert self.eq(via,C)
        return proj

    def dwork_test(self,x,period=True):
        p,k=self.p,self.k
        s=self.pow(x,p)
        ui=self.pow(self.one-s,-1)
        l=self.logq(x)
        w=self.C(0)
        for r in range(k):
            Ar=self.prod(self.seq(euler_moment(r),s),self.pow(ui,r+1))
            w+=(-p)**r*self.prod(Ar,self.H(p-1,r+1,x))
        assert self.eq(w,l)
        if period:
            v=self.C(0);xj=self.one
            for j in range(1,p**k):
                xj=self.prod(xj,x)
                if j%p:
                    v+=pow(j,-1,self.M)*xj
            assert self.eq(v,self.prod(self.one-self.pow(x,p**k),l))

    def normalized(self,n,x):
        p,k=self.p,self.k
        a,power=0,1
        while power*p<=n:
            a,power=a+1,power*p
        v=self.C(power)
        for m in range(min(a+1,k)):
            i=a-m
            b,r=divmod(n//p**i,p)
            z=self.pow(x,p**i)
            s=self.pow(z,p)
            sb=self.pow(s,b)
            ui=self.pow(self.one-s,-1)
            h=k-m
            E=[self.prod(self.seq(euler_moment(j),s),self.pow(ui,j+1))
               for j in range(h)]
            for ell in range(h):
                tail=sum((comb(ell,j)*b**(ell-j)*E[j] for j in range(ell+1)),
                         self.C(0))
                G=E[ell]-self.prod(sb,tail)
                term=self.prod(G,self.H(p-1,ell+1,z))
                term+=b**ell*self.prod(sb,self.H(r,ell+1,z))
                v+=p**m*(-p)**ell*term
        return v

    def values(self,n,x,c=1):
        p,k=self.p,self.k
        z=self.pow(x,(n+1)//2)
        xi=self.pow(x,-1);w=self.pow(z,-p);wi=self.pow(w,-1)
        h=(p-1)//2;g=p-n-1
        D=self.projections(x)+c*(self.pow(w,2)+self.pow(wi,2))
        for m in range(k):
            D+=p**m*(self.H(g,m+1,x)+self.H(g,m+1,xi))
        A=self.projections(z)-self.projections(-z)+c*(w+wi)
        A+=self.prod(w,self.H(n,1,x)-self.H(h,1,x))
        A+=self.prod(wi,self.H(n,1,xi)-self.H(h,1,xi))
        X=self.prod(D-self.prod(wi,A),self.pow(self.pow(w,2)-self.one,-1))
        Y=self.prod(D-self.prod(w,A),self.pow(self.pow(wi,2)-self.one,-1))
        return X,Y,A,D


def panel():
    rows={}
    periods=0
    for n in range(3,42,2):
        for p in primerange(n+2,n+29):
            B=nmod_poly([1]*n,p)
            for f,_ in B.factor()[1]:
                if f.degree()>6:continue
                for k in (1,2,3,4,5):
                    a=Algebra(p,f,k)
                    x=a.pow(nmod_poly([0,1],a.M),p**(k*a.d))
                    assert a.pow(x,n)==a.one
                    X,Y,S,T=a.values(n,x)
                    assert a.eq(X,a.one+a.H(n,1,x))
                    assert a.eq(Y,a.one+a.H(n,1,a.pow(x,-1)))
                    if p<=13:
                        test=p**k<=4000
                        a.dwork_test(x,test)
                        periods+=test
                    rows[k]=rows.get(k,0)+1
    return rows,periods


def exact_anchors():
    # The old naive p^3 extension omitted exactly this correction.
    p,n=11,3
    fac=nmod_poly([1,1,1],p)
    a=Algebra(p,fac,3)
    x=a.pow(nmod_poly([0,1],a.M),p**6)
    X,Y,S,T=a.values(n,x)
    assert a.reduce(T)==nmod_poly([886],11**3)
    u=a.one-a.pow(x,p)
    g=p-n-1
    tail=a.C(0)
    for m in range(3):
        tail+=p**m*(a.H(g,m+1,x)+a.H(g,m+1,a.pow(x,-1)))
    s=a.pow(x,p);si=a.pow(x,-p)
    naive=s+si+a.prod(s+si-a.C(2),a.logq(x))+tail
    assert a.reduce(naive)==nmod_poly([644],11**3)
    assert a.reduce(T-naive)==a.reduce(-2*p*p*a.prod(a.H(p-1,3,x),a.pow(u,-1)))

    # Exact above-degree Q3 residue class, with a controlled scalar shift
    # to depths 2,3,4 at x=2. This is a deformation, not the original.
    n,p=25,31
    f=nmod_poly([-2,1],p)
    depth=[]
    for h in (2,3,4):
        a=Algebra(p,f,h+1)
        x=a.pow(nmod_poly([0,1],a.M),p**(h+1))
        F=a.one+a.H(n,1,x)
        shift=(p**h-int(F[0]))%a.out
        assert shift%p==0
        got=a.values(n,x,1+shift)[0]
        assert int(a.reduce(got)[0])==p**h
        y=a.pow(a.C(4),p**(h+1))
        gg=a.reduce(a.values(n,y,1+shift)[0])
        assert int(gg[0])%p==0 and int(gg[0])%p**2!=0
        d=lcm(*range(1,n+1))
        J=int(fmpz_poly([1]*n).resultant(fmpz_poly(
            [(1+shift)*d]+[d//j for j in range(1,n+1)])))
        assert J%p**(h+1)==0 and J%p**(h+2)!=0
        depth.append((h,shift,h+1))
    # The omitted third-digit term is already nonzero at the two actual
    # stationary roots, without moving the constant.
    a=Algebra(31,nmod_poly([-2,1],31),3)
    actual=[]
    for r in (2,4):
        x=a.pow(a.C(r),31**3)
        z=a.pow(x,13)
        w=a.pow(z,-31)
        wi=a.pow(w,-1)
        def correction(t):
            return -2*a.prod(a.H(30,3,t),a.pow(a.one-a.pow(t,31),-1))
        dA=correction(z)-correction(-z)
        dB=correction(x)
        dF=a.prod(dB-a.prod(wi,dA),a.pow(a.pow(w,2)-a.one,-1))
        actual.append(int(a.reduce(31**2*dF)[0])//31**2)
    assert actual==[8,3]
    return depth,actual


def normalized_test():
    rows=0
    for p,d,r in [(7,3,2),(11,5,3),(13,3,3),(19,9,4),(31,5,2)]:
        assert pow(r,d,p)==1 and r!=1
        for k in (1,2,3,4):
            a=Algebra(p,nmod_poly([-r,1],p),k)
            x=a.pow(a.C(r),p**k)
            for m in (3,5,15,37,77):
                n=d*m
                v=1
                while v*p<=n:v*=p
                ans=0
                root=int(x[0])
                w=1
                for j in range(1,n+1):
                    w=w*root%a.out
                    g,j0= v,j
                    while j0%p==0:g,j0=g//p,j0//p
                    ans=(ans+g*w*pow(j0,-1,a.out))%a.out
                ans=(ans+v)%a.out
                assert int(a.reduce(a.normalized(n,x))[0])==ans
                rows+=1
    anchors=[]
    for p,s,r,u in [(59,5479580015,45,57),(3511,533475406885216185,2,3500)]:
        a=Algebra(p,nmod_poly([-r,1],p),3)
        x=a.pow(a.C(r),p**3)
        n=s*s
        assert a.pow(x,n)==a.one
        val=int(a.reduce(a.normalized(n,x))[0])
        assert val==u*p*p
        anchors.append((p,s,r,u))
    return rows,anchors


if __name__=="__main__":
    print("exact shifted depth controls:",exact_anchors())
    print("comparisons by precision and independent periodic sums:",panel())
    print("normalized arbitrary-degree literal checks and actual large anchors:",normalized_test())
