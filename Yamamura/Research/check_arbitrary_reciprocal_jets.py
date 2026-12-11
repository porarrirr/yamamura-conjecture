"""Exact unramified reflection and midpoint tests (python-flint, SymPy)."""
from math import isqrt, comb, lcm
from fractions import Fraction
from flint import nmod_poly
from sympy import primerange, factorint
def has_odd_order(p, P):
    d = p**P.degree()-1
    return nmod_poly([0,1],p).pow_mod(d//(d & -d),P) == 1


def order(p, P):
    X = nmod_poly([0, 1], p)
    d = p**P.degree()-1
    for q in factorint(d):
        while d % q == 0 and X.pow_mod(d//q, P) == 1:
            d //= q
    return d


def teich(p, P, k):
    M = p**k
    Q = nmod_poly(list(map(int, P.coeffs())), M)
    X = nmod_poly([0, 1], M)
    z = X.pow_mod(p**(P.degree()*(k-1)), Q)
    assert z.pow_mod(p**P.degree()-1, Q) == 1
    return z, Q


def direct(p, n, e, P, k=2):
    z, Q = teich(p, P, k)
    w = z*0+p**e
    for t in range(k):
        a=z.pow_mod(p**(e-t),Q)
        wj=a
        for j in range(1,n//p**(e-t)+1):
            if j%p:
                w += p**t*pow(j,-1,p**(k-t))*wj
            wj=wj*a % Q
    return w


def scalar_norm(p, P, A):
    B=A.pow_mod((p**P.degree()-1)//(p-1),P)
    assert B.degree()<=0
    return int(B[0])


def whole_class(p,b,s,e):
    n=s*s
    X=nmod_poly([0,1],p)
    H=sum(pow(j,-1,p)*X**(j-1) for j in range(1,b+1))
    factors=H.factor()[1]
    marked=[P for P,_ in factors if P != X-1 and X.pow_mod(n,P)==1]
    P0=X*0+1
    for P in marked:
        P0*=P
    d=n-1-P0.degree()
    C=(-1)**(d*b)*pow(b,-d,p)*pow(int(P0[0]),-1,p)
    for P,m in factors:
        if P in marked:
            D=(X-1)*P0.derivative()
            T=n*X.pow_mod(n-1,P)*D.pow_mod(p**P.degree()-2,P)%P
        elif P == X-1:
            T=n*P0.pow_mod(p**P.degree()-2,P)%P
        else:
            T=(X.pow_mod(n,P)-1)*((X-1)*P0).pow_mod(p**P.degree()-2,P)%P
        C=C*pow(scalar_norm(p,P,T),m,p)%p
    assert C
    vals=[]
    for P in marked:
        k=2
        w=direct(p,n,e,P,k)
        while w==0 and k<4:
            k+=1
            w=direct(p,n,e,P,k)
        assert w!=0
        a=min(next(i for i in range(k) if int(c)%p**(i+1)) for c in w.coeffs() if c)
        W=nmod_poly([int(c)//p**a for c in w.coeffs()],p)
        C=C*scalar_norm(p,P,W)%p
        vals.append((list(map(int,P.coeffs())),a))
    V=sum((len(P)-1)*v for P,v in vals)
    return vals,V,C,pow(C,(p-1)//2,p)


def prefix_for(p, x, Q, k):
    out = [x*0]
    power = x
    pk=p**k
    for j in range(1,p):
        out.append(out[-1]+pow(j,-1,pk)*power)
        power=power*x % Q
    return out


def digits(p,b,F,z,Z,first=False):
    degree=F.degree()
    x=nmod_poly([int(c)%p for c in z.coeffs()],p)
    y=x.pow_mod(p**(degree-1),F)
    T=prefix_for(p,z,Z,2)[b]
    assert all(int(c)%p==0 for c in T.coeffs())
    A=nmod_poly([int(c)//p for c in T.coeffs()],p)
    h=prefix_for(p,y,F,1)
    S=sum(x.pow_mod(i,F) for i in range(b))
    u=x.pow_mod((-b)%(p**degree-1),F)
    C=(A+int(first)+h[-1]*S)*u%F
    return x,h[-1],C,[C+z for z in h]


def anchor(p,b,o,r):
    d=1
    for l,k in factorint(o).items():
        d*=l**((k+1)//2)
    for e in range(2,13):
        P=p**(e-1)
        L=(b*p+r)*P
        U=L+P
        lo=isqrt(L-1)+1
        j=((lo+d-1)//d)|1
        while (s:=j*d)**2<U:
            n=s*s
            k=n.bit_length()-1
            if s%p and 3*(1<<k)<=2*n and 4*n<7*(1<<k):
                return s,e
            j+=2
    return None


def reciprocal(p,F):
    c=list(reversed(F.coeffs()))
    return nmod_poly(c,p)*pow(int(c[-1]),-1,p)


def split_direct(p,n,e,F,k):
    z,Q=teich(p,F,k)
    assert F.degree()==1
    z=int(z[0])
    pk=p**k
    acc=p**e
    for t in range(k):
        a=pow(z,p**(e-t),pk)
        y=a
        for j in range(1,n//p**(e-t)+1):
            if j%p:
                acc += pow(j,-1,p**(k-t))*y*p**t
            y=y*a%pk
    return acc%pk,z


def moments(a,N,m,P):
    if N==0:
        return [0]*m,1
    h=N//2
    V,x=moments(a,h,m,P)
    W=[(V[j]+x*sum(comb(j,i)*pow(h,j-i,P)*V[i] for i in range(j+1)))%P
       for j in range(m)]
    x=x*x%P
    if N%2:
        W=[(w+x*pow(2*h,j,P))%P for j,w in enumerate(W)]
        x=x*a%P
    return W,x


def moment_quotient(a,N,m,P):
    """Independent rational generating function expanded in an auxiliary variable."""
    x=pow(a,N,P)
    inv=pow(1-a,-1,P)
    out=[]
    for j in range(m):
        prev=a*out[-1] if out else 1
        out.append((prev-x*comb(N,j))*inv%P)
    coeff=[1]
    W=[]
    for j in range(m):
        W.append(sum(u*v for u,v in zip(coeff,out))%P)
        nxt=[0]*(len(coeff)+1)
        for i,v in enumerate(coeff):
            nxt[i]+=i*v
            nxt[i+1]+=(i+1)*v
        coeff=nxt
    return W,x


def blocked_harmonic(p,a,J,m):
    P=p**m
    B,R=divmod(J,p)
    a0=pow(a,p,P)
    W,x=moments(a0,B,m,P)
    if a0%p!=1:
        assert (W,x)==moment_quotient(a0,B,m,P)
    total=0
    y=1
    for i in range(1,p):
        y=y*a%P
        u=pow(i,-1,P)
        v=u
        for j in range(m):
            total+=y*W[j]*v
            v=v*(-p*u)%P
        if i<=R:
            total+=x*y*pow(B*p+i,-1,P)
    return total%P


def split_fast(p,n,e,F,k):
    assert F.degree()==1
    z=pow((-int(F[0]))%p,p**(k-1),p**k)
    acc=p**e
    for t in range(k):
        a=pow(z,p**(e-t),p**(k-t))
        acc+=p**t*blocked_harmonic(p,a,n//p**(e-t),k-t)
    return acc%p**k,z


def deep_grid(p,D,k,F,G,regular):
    n0=D*p*p
    values=[]
    for T in (F,G):
        acc,z=split_fast(p,n0,k,T,k)
        e0=pow(z,p,p)
        current=pow(e0,D*p,p)
        row=[acc]
        for j in range(1,p):
            current=current*e0%p
            row.append((row[-1]+p**(k-1)*pow(j,-1,p)*current)%(p**k))
        t=(p-1)//2
        assert split_fast(p,n0+t*p,k,T,k)[0]==row[t]
        values.append(row)
    odd=angular=squares=0
    deeper=[]
    def val(v):
        i=0
        while v%p==0:
            i+=1
            v//=p
        return i,v
    for i,(v,w) in enumerate(zip(*values)):
        if not v or not w:
            deeper.append(i)
            continue
        vv,vu=val(v)
        ww,wu=val(w)
        if (vv+ww)%2:
            odd+=1
        elif pow(regular*vu*wu,(p-1)//2,p)==p-1:
            angular+=1
        else:
            squares+=1
    return odd,angular,squares,deeper


def moment_controls():
    count=0
    for p in (5,7,11,17,23):
        for a in (1,2,p-1):
            for m in range(1,7):
                P=p**m
                for J in (0,1,p-1,p,3*p+2,5*p*p+3):
                    ref=sum(pow(a,j,P)*pow(j,-1,P) for j in range(1,J+1) if j%p)%P
                    assert blocked_harmonic(p,a,J,m)==ref
                    count+=1
    return count


def third_split_grid(p,b,r,F,G,regular):
    n0=(b*p+r)*p*p
    d=(b*p+r)*p
    values=[]
    for T in (F,G):
        acc,z=split_direct(p,n0,3,T,3)
        e0=pow(z,p,p)
        current=pow(e0,d,p)
        row=[acc]
        for j in range(1,p):
            current=current*e0%p
            row.append((row[-1]+p*p*pow(j,-1,p)*current)%(p**3))
        chk=t=(p-1)//2
        assert split_direct(p,n0+t*p,3,T,3)[0]==row[chk]
        values.append(row)
    odd=angular=squares=0
    deeper=[]
    for i,(v,w) in enumerate(zip(*values)):
        if not v or not w:
            deeper.append(i)
            continue
        vv=2 if v%p**2==0 else 1
        ww=2 if w%p**2==0 else 1
        if (vv+ww)%2:
            odd+=1
        elif pow(regular*(v//p**vv)*(w//p**ww),(p-1)//2,p)==p-1:
            angular+=1
        else:
            squares+=1
    return odd,angular,squares,deeper


def deep_anchor(p,b,D,k,s0,F,G,reg):
    X=nmod_poly([0,1],p)
    H=sum(pow(j,-1,p)*X**(j-1) for j in range(1,b+1))
    factors=[T for T,_ in H.factor()[1] if T!=X-1]
    L=lcm(2*p,*(p**T.degree()-1 for T in factors))
    for e in range(k,16*L.bit_length()+200):
        low=D*p**(e-k+1)
        high=low+p**(e-k+1)
        for B in range(low.bit_length()-1,high.bit_length()):
            left=max(low,3*(1<<B)//2)
            right=min(high,7*(1<<B)//4)
            if left>=right:
                continue
            lo=isqrt(left-1)+1
            s=lo+(s0-lo)%L
            if s*s>=right:
                continue
            n=s*s
            marked=[T for T in factors if X.pow_mod(n,T)==1]
            assert set(tuple(map(int,T.coeffs())) for T in marked)=={tuple(map(int,F.coeffs())),tuple(map(int,G.coeffs()))}
            vals=[]
            c=reg
            for T in (F,G):
                v,z=split_fast(p,n,e,T,k)
                assert v
                depth=0
                while v%p==0:
                    v//=p
                    depth+=1
                vals.append(depth)
                c=c*v%p
            return s,e,B,vals,c,pow(c,(p-1)//2,p)
    raise AssertionError("anchor bound")


def main():
    checks=both=0
    nonzero_blocks=0
    midpoint=[]
    first_controls=0
    grids=[]
    third=[]
    further=[]
    omissions=[]
    split179=None
    shadows=[]
    for p in primerange(5,340):
        X=nmod_poly([0,1],p)
        h=X*0
        maxb=min(p-2,64 if p>100 else p-2)
        for b in range(1,maxb+1):
            h+=pow(b,-1,p)*X**(b-1)
            if b<3:continue
            g=h.gcd(reciprocal(p,h))
            for F,_ in g.factor()[1]:
                G=reciprocal(p,F)
                if F==X-1 or not has_odd_order(p,F):
                    continue
                if tuple(map(int,F.coeffs()))>tuple(map(int,G.coeffs())):
                    continue
                f=F.degree()
                both+=1
                z,Z=teich(p,F,2)
                d=p**f-1
                x,H,C,M=digits(p,b,F,z,Z)
                y,I,D,N=digits(p,b,F,z.pow_mod(d-1,Z),Z)
                K=(C+H-x*D)%F
                Kinv=(D+I-y*C)%F
                assert Kinv==(-y*K)%F
                for r in range(p):
                    assert (x*N[r]-M[p-1-r]+K)%F==0
                    if not M[p-1-r] and not N[p-1-r] and K:
                        assert M[r]==K and N[r]==Kinv
                    checks+=1
                nonzero_blocks+=bool(H)
                if f>4:
                    continue
                for stabilized in (False,True):
                    _,_,_,Mv=digits(p,b,F,z,Z,first=not stabilized)
                    _,_,_,Nv=digits(p,b,F,z.pow_mod(d-1,Z),Z,first=not stabilized)
                    change=(Mv[0]+H-x*Nv[0])%F
                    assert all((x*Nv[r]-Mv[p-1-r]+change)%F==0 for r in range(p))
                    for r in (0,(p-1)//2,p-1):
                        e=2 if stabilized else 1
                        n=(b*p+r)*p**(e-1)
                        Gv=direct(p,n,e,F,2)
                        assert all(int(c)%p==0 for c in Gv.coeffs())
                        J=nmod_poly([int(v)//p for v in Gv.coeffs()],p)
                        J=J.pow_mod(p**((-e)%f),F)
                        assert J==x.pow_mod(b,F)*Mv[r]%F
                        first_controls+=1
                o=order(p,F)
                r0=(p-1)//2
                if F==G:
                    assert f%2==0 and x.pow_mod(p**(f//2),F)==y
                    q=p**(f//2)
                    beta=x.pow_mod((o+1)//2,F)
                    w=M[r0]*beta.pow_mod(d-1,F)%F
                    v=w.pow_mod(q,F)
                    t=(w+v)*pow(2,-1,p)%F
                    u=K*beta.pow_mod(d-1,F)*pow(2,-1,p)%F
                    assert w==t+u and v==t-u and v*w%F==(t*t-u*u)%F
                    if K:
                        assert M[r0] and u.pow_mod(q-1,F)==nmod_poly([-1],p)
                a=anchor(p,b,o,r0)
                if a is not None and M[r0] and N[r0]:
                    s,e=a
                    for T in (F,G):
                        assert direct(p,s*s,e,T,2)
                    observed=whole_class(p,b,s,e)
                    midpoint.append((p,b,r0,o,list(map(int,F.coeffs())),bool(K),bool(H),a,observed))
                    signature=sorted(tuple(map(int,T.coeffs())) for T in (F,) if F==G)
                    if F!=G:
                        signature=sorted(tuple(map(int,T.coeffs())) for T in (F,G))
                    if sorted(tuple(T) for T,_ in observed[0])==signature:
                        def pair(R,S):
                            out=scalar_norm(p,F,R)
                            if F!=G:
                                out=out*scalar_norm(p,F,S)%p
                            return out
                        reg=observed[2]*pow(pair(M[r0],N[r0]),-1,p)%p
                        good=square=0
                        deeper=[]
                        for r in range(p):
                            U=pair(M[r],N[r])
                            if U==0:
                                deeper.append(r)
                            elif pow(reg*U,(p-1)//2,p)==p-1:
                                good+=1
                            else:
                                square+=1
                        grids.append((p,b,good,square,deeper,reg))
                        def dropped(T,U):
                            d0=p**f-1
                            return U*sum(T.pow_mod(i-b+d0,F) for i in range(b))%F
                        false_unit=reg*pair(M[r0]-dropped(x,H),N[r0]-dropped(y,I))%p
                        wrong=pow(false_unit,(p-1)//2,p)
                        if wrong!=observed[3]:
                            omissions.append((p,b,observed[3],wrong))
                        if p==179:
                            split179=(p,b,s,F,G,reg)
                        for dr in deeper:
                            assert F.degree()==G.degree()==1
                            expected=third_split_grid(p,b,dr,F,G,reg)
                            D=b*p+dr
                            assert deep_grid(p,D,3,F,G,reg)==expected
                            third.append((p,b,dr,expected))
                            stack=[(D*p+t,4) for t in expected[-1]]
                            while stack:
                                v,k=stack.pop()
                                row=deep_grid(p,v,k,F,G,reg)
                                further.append((p,b,v,k,row))
                                if k<24:
                                    stack.extend((v*p+t,k+1) for t in row[-1])
                for r in range(p):
                    if M[p-1-r] or N[p-1-r] or not K:
                        continue
                    a=anchor(p,b,o,r)
                    if not a:
                        continue
                    s,e=a
                    L=anchor(p,b,o,p-1-r)
                    if L is not None:
                        t,v=L
                        assert direct(p,t*t,v,F,2)==direct(p,t*t,v,G,2)==0
                    observed=whole_class(p,b,s,e)
                    shadows.append((p,b,r,o,list(map(int,F.coeffs())),list(map(int,G.coeffs())),a,L,observed))
    print("opposite-digit checks",checks,"inverse classes",both,"nonzero full-log block contributions",nonzero_blocks)
    print("midpoint anchors",len(midpoint),flush=True)
    for row in midpoint[:28]:print(row)
    print("reflected deep pairs",len(shadows),flush=True)
    for row in shadows[:28]:print(row)
    print("original-polynomial first and stable checks",first_controls)
    print("actual recurrent complete first-digit grids",grids)
    print("third-digit grids",third)
    print("deeper moment-block parent counts",
          [(k,sum(v[3]==k for v in further)) for k in sorted({r[3] for r in further})])
    print("last grid",further[-1])
    unresolved=sum(len(row[-1]) for p,b,v,k,row in further if k==24)
    print("unresolved at cap",unresolved)
    p,b,s,F,G,reg=split179
    last_precision=max(v[3] for v in further)
    assert last_precision==16 and not any(row[-1] for _,_,_,k,row in further if k==last_precision)
    witness=next(v for v in further if v[3]==last_precision)
    depth_D=witness[2]*p
    positive=deep_anchor(p,b,depth_D,last_precision,s,F,G,reg)
    assert positive[1:]==(134,1008,[1,15],22,1)
    print("actual depth-16 square example",positive)
    for child in range(1,p):
        negative=deep_anchor(p,b,depth_D+child,last_precision,s,F,G,reg)
        if negative[-1]==p-1:
            print("actual depth-16 nonsquare example (last digit)",child,negative)
            assert negative[3]==[1,15]
            break
    else:
        raise AssertionError("expected both angular classes")
    out=[Fraction(0)]*3
    out[1]=Fraction(next(x[2] for x in grids if x[0]==p),p)
    out[2]=Fraction(next(x[3] for x in grids if x[0]==p),p)
    for a,b,r,cell in third:
        if a==p:
            for i,c in enumerate(cell[:3]):
                out[i]+=Fraction(c,p**2)
    for a,b,D,k,cell in further:
        for i,c in enumerate(cell[:3]):
            out[i]+=Fraction(c,p**(k-1))
    assert sum(out)==1 and not unresolved
    print("p=179 normalized cell measure (odd, angular, square)", [float(t) for t in out])
    print("incorrect midpoint signs if the full blocks are dropped",omissions)
    assert omissions
    print("moment/direct comparisons",moment_controls())
    assert checks==693 and both==11 and nonzero_blocks==9 and len(midpoint)==11

if __name__=="__main__":
    main()
