#!/usr/bin/env python3
"""Finite and exact-resultant checks for the partial-inversion scalar jet."""
from math import gcd,lcm
from functools import reduce
from flint import nmod_poly, fmpz_mod_poly_ctx
from sympy import Poly, cyclotomic_poly, primerange, primitive_root, resultant, symbols

def cheb(X,p):
    T=[2+0*X,X]; U=[1+0*X,X]
    for j in range(2,p+1):
        T.append(X*T[-1]-T[-2])
        U.append(X*U[-1]-U[-2])
    return T,U

def trace_jets(n,u,X,cs):
    h=(n+1)//2
    T,U=cheb(X,h)
    a=[c*u**j for j,c in enumerate(cs)]+[0]
    P=2*a[h]+0*X; D=0*X; Q=1+0*X
    for j in range(1,h+1):
        P+=(a[h-j]+a[h+j])*T[j]
        D+=(a[h-j]-a[h+j])*U[j-1]
        if j<h:Q+=T[j]
    return P,D,Q

def make(n,u,X,cs,L,df,reduce_poly=lambda x:x):
    h=(n+1)//2
    P,D,Q=[reduce_poly(c) for c in trace_jets(n,u,X,cs)]
    W=u*u+1-u*X
    B=X*X-4
    R=(u+1)*P-(u-1)*(X+2)*D
    Delta=2*(u*u-1)-4*h*W
    def check(t):assert reduce_poly(t)==0
    check(W*(df(P)-h*D)-L*u*(u-1)*Q)
    check(W*(X*D+B*df(D)-h*P)-L*u*(u+1)*(X-2)*Q)
    check(W*df(reduce_poly(P*P-B*D*D))-2*L*u*Q*((u-1)*P-(u+1)*(X-2)*D))
    check((u+1)*(X-2)*df(R)+h*(u-1)*R-Delta*D)
    return [reduce_poly(c) for c in (P,D,Q,R,Delta)]

def order(f,t):
    j=0
    while not f(t) and f:
        f=df(f)
        j+=1
    return j

def df(x):
    return x.derivative()

def legendre(x,p):
    return pow(int(x)%p,(p-1)//2,p)

def actual_237():
    n,p,a,b=237,317,79,3
    q=p*p; h=(n+1)//2
    X=nmod_poly([0,1],p)
    f=nmod_poly([1]+[pow(i,-1,p) for i in range(1,n+1)],p)
    g=nmod_poly([1]*n,p)
    S=f.gcd(g)
    assert S==nmod_poly([247,212,1],p)
    assert S.factor()[1]==[(S,1)]
    assert pow(X,n,S)==1 and all(pow(X,n//ell,S)!=1 for ell in (3,79))
    assert pow(X,p,S)==pow(X,80,S) # actual 79-fixed, 3-inverted Frobenius
    u=int(pow(X,3*pow(3,-1,a),S)[0])
    assert u==212
    P,D,Q,R,Delta=make(n,u,X,[1]+[pow(i,-1,p) for i in range(1,n+1)],1,df)
    assert int(Delta(-1))==262
    assert (order(P,-1),order(D,-1),order(R,-1))==(2,2,3)

    C=fmpz_mod_poly_ctx(q)
    F=C([1]+[pow(i,-1,q) for i in range(1,n+1)])
    z=pow(C([0,1]),p*p,C([247,212,1]))
    S2=C([247,212,1])
    assert pow(z,n,S2)==1
    AA=F.compose_mod(z,S2)
    BB=F.compose_mod(pow(z,80,S2),S2)
    assert AA==C([36455,6340]) and BB==C([99221,94149])
    av=[int(x) for x in AA.coeffs()]
    assert all(x%p==0 for x in av) and any(av)
    V=int(S.resultant(nmod_poly([x//p for x in av],p)))%p
    assert V==70
    Gc,rem=divmod(g,S);assert not rem
    U=int(Gc.resultant(f))%p
    assert U==26 and legendre(n*U*V,p)==p-1

    # Independently multiply the coefficient-norm polynomial modulo p²:
    # all 78 labels of K_79 split, and the primitive real 3-trace is -1.
    generator=pow(int(primitive_root(p)), p*(p-1)//79,q)
    assert pow(generator,79,q)==1 and generator%p!=1
    Z=C([0,1]); C0=C([1])
    arr=[1]+[pow(i,-1,q) for i in range(1,n+1)]
    T,Uj=cheb(Z,h)
    # Only the first 3 derivatives at y=-1 are required, not 78 full polynomials.
    def four_jets(T):
        rows=[]
        for t in T:
            vals=[]
            for j in range(3):
                vals.append(int(t(-1))); t=df(t)
            rows.append(vals)
        return rows
    tv,uv=four_jets(T),four_jets(Uj)
    checked=[]
    for i in range(1,79):
        u2=pow(generator,i,q)
        a0=[c*pow(u2,j,q)%q for j,c in enumerate(arr)]+[0]
        pv=[]; dv=[]
        for k in range(3):
            pv.append((2*a0[h]*(k==0)+sum((a0[h-j]+a0[h+j])*tv[j][k] for j in range(1,h+1)))%q)
            dv.append(sum((a0[h-j]-a0[h+j])*uv[j-1][k] for j in range(1,h+1))%q)
        coeff=[((u2+1)*pv[k]-(u2-1)*(dv[k]+(k*dv[k-1] if k else 0)))%q for k in range(3)]
        def mn(v):return min(0 if x%p else 1 if x%q else 2 for x in v)
        assert mn(coeff)==mn([pv[0],dv[0]])
        if mn(coeff):
            checked.append((u2,u2%p,mn(coeff)))
        C0*=C(coeff)
    assert checked==[(88021,212,1)]
    cc=[int(x) for x in C0.coeffs()]
    assert all(c%p==0 for c in cc) and any(cc)
    print("actual partial pair",n,p,"u",u,"y",-1,"P,D,R orders",2,2,3,
          "depth",checked,"norm content depth",1,"angular",26,70,flush=True)

def local_synthetic():
    n,p,u,y0=15,19,7,4
    h=(n+1)//2
    X=nmod_poly([0,1],p);y=X+y0; M=X**6
    W=u*u+1-u*y;B=y*y-4
    Delta=2*(u*u-1)-4*h*W
    assert not Delta(0)
    def inv(a):
        g,b,_=a.xgcd(M)
        assert g==1
        return b%M
    invW=inv(W); invB=inv(B)
    T,_=cheb(y,h)
    Q=1+sum(T[1:h])
    assert not Q(0) and Q.derivative()(0)
    rows=[]
    for Z in (Q,nmod_poly([1],p)):
        P=nmod_poly([],p);D=P
        for k in range(5):
            a=(h*D+u*(u-1)*(Z*invW%M))%M
            b=((h*P-y*D+u*(u+1)*((y-2)*Z*invW%M))*invB)%M
            P+=int(a[k])*pow(k+1,-1,p)*X**(k+1)
            D+=int(b[k])*pow(k+1,-1,p)*X**(k+1)
        R=(u+1)*P-(u-1)*(y+2)*D
        rows.append((order(P,0),order(D,0),order(R,0)))
    assert rows==[(2,2,4),(1,1,3)]
    print("synthetic exceptional line",rows,flush=True)

def exact_content(n,a,b):
    u,y,t=symbols("u y t")
    Ua=Poly(cyclotomic_poly(a,u),u)
    # Trace polynomial of the b-th cyclotomic: phi_b(v)=v^d Q_b(v+1/v).
    v=symbols("v");Zb=Poly(cyclotomic_poly(b,v),v);d=Zb.degree()//2
    T,_=cheb(y,d)
    Qb=Zb.nth(d)+sum(Zb.nth(d+j)*T[j] for j in range(1,d+1))
    L=lcm(*range(1,n+1))
    def red(e):return Poly(e,u).rem(Ua).as_expr()
    fn=lambda e:Poly(e,y).diff().as_expr()
    P,D,Q,R,_=make(n,u,y,[L]+[L//j for j in range(1,n+1)],L,fn,red)
    def content(S):
        Q1=red(resultant(Qb,red(S),y))
        Q2=Poly(resultant(Ua.as_expr(),Q1,u),t)
        v=abs(reduce(gcd,(int(x) for x in Q2.all_coeffs())))
        assert v
        while (b0:=gcd(v,2*n))!=1:v//=b0
        return v
    v=content(P+t*D)
    w=content(R+t*fn(R)+t*t*fn(fn(R)))
    assert v==w
    print("integer resultant contents",n,a,b,v,flush=True)

def silent_degree_replay():
    n=3**6*7**4
    M=1<<(n.bit_length()-1)
    assert 6*M<=4*n<7*M
    split=(1,4,16); full=(47,59,62); partial=(31,55,61)
    hs=(1,2,4,8,16,31,32,47,55,59,61,62)
    rows=[]; counts=[0,0,0]
    expected=[
        (883,2,2,441,881,748,882),
        (4159,1,420,63,3458,3337,1),
        (5419,1,322,63,5244,4288,1),
        (47629,1,36,567,29341,16291,1),
        (388963,1,4,194481,309821,362860,388962),
        (734707,1,2,21609,734705,567457,734706)]
    for p in primerange(5,n//2+1):
        cls=p%63
        if cls in split:c=0
        elif cls in full:c=1
        elif cls in partial:c=2
        else:continue
        counts[c]+=1
        pe,e=p,1
        while pe*p<=n:pe*=p;e+=1
        m=n//pe
        X=nmod_poly([0,1],p)
        f=nmod_poly([pow(j,-1,p) for j in range(1,m+1)],p)
        S=(pow(X,n,f)-1).gcd(f)
        if S.degree()==0:continue
        for g,_ in S.factor()[1]:
            d=gcd(n,p**g.degree()-1)
            for l in (3,7):
                while d%l==0 and pow(X,d//l,g)==1:d//=l
            if d%63!=0:continue
            assert c==0 and g.degree()==1 and S==g
            root=-int(g[0])%p
            z=pow(root,p,p*p)
            assert pow(z,d,p*p)==1
            term=pow(z,p**(e-1),p*p)
            inv=[0,1]
            for j in range(2,p):inv.append((-(p//j)*inv[p%j])%p)
            rr=1; val=p if e==1 else 0
            for j in range(1,n//(pe//p)+1):
                rr=rr*term%(p*p)
                ca=p*inv[j%p] if j%p else pow(j//p,-1,p*p)
                val=(val+ca*rr)%(p*p)
            assert val%p==0 and val!=0
            w=pow(root,d//63,p)
            sm=(1+2*sum(pow(w,9*j,p) for j in (1,2,4)))%p
            assert sm*sm%p==p-7
            eta=[sum(pow(w,j*h,p) for h in hs)%p for j in (1,5)]
            us=[(43+41*t+8*t*t-(9+9*t+2*t*t)*sm)%p for t in eta]
            assert all(us)
            rows.append((p,e,m,d,root,val//p,legendre(us[0]*us[1],p)))
            if p==883:
                assert n//p==2*p+216 and us==[738,599]
    assert rows==expected and counts==[5769,5775,5830]
    print("actual silent-degree selected pool",n,"split/full/partial counts",counts,flush=True)
    for row in rows:print("marked-prime pool",row,flush=True)


def full_883_window():
    p=883;P=p*p
    z=pow(-2,p,P);L=sum(pow(z,j,p)*pow(j,-1,p) for j in range(1,p))%p
    a=(z+z*z*pow(2,-1,P)+p*(1+z)*L)%P
    assert (z,L,a)==(244589,9,527151)
    def digits(a,c):
        row=[a]
        for j in range(1,p):
            a=(a+c*pow(-2,j,p)*pow(j,-1,p))%p
            row.append(a)
        return row
    row=digits(a//p,4)
    assert [j for j,x in enumerate(row) if not x]==[636] and row[216]==748
    r=636;k=2*p+r;P3=p**3;z=pow(-2,P,P3)
    a=(z+z*z*pow(2,-1,P3)
       +p*sum(pow(z,j,P3)*pow(j,-1,P) for j in range(1,k+1) if j%p)
       +P*sum(pow(z,j,p) for j in range(k))*L)%P3
    c=pow(z,k,p)
    assert (z,a,c)==(542908133,66273565,613)
    row=digits(a//P,c)
    assert [j for j,x in enumerate(row) if not x]==[182,505]
    assert sum(legendre(x,p)==p-1 for x in row)==422
    assert 1456**2<k*p<(k+1)*p<1457**2
    assert 43239**2<k*P<43281**2<(k+1)*P<43323**2
    assert 43281%21==0 and (43281**2//p)%p==489
    assert row[489]==483 and legendre(483,p)==p-1
    print("complete low 883 band scales", "zero row",636,"next zeros",
          [182,505],"second exact nonsquare",43281**2,flush=True)


if __name__=="__main__":
    actual_237()
    local_synthetic()
    silent_degree_replay()
    full_883_window()
    for n,a,b in ((15,3,5),(21,3,7),(35,5,7),(45,9,5)):
        exact_content(n,a,b)
