"""Exact unramified reflection and midpoint tests (python-flint, SymPy)."""
from math import isqrt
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


def digit_data(p,F,z,Q):
    d=F.degree()
    x=nmod_poly([int(v)%p for v in z.coeffs()],p)
    y=x.pow_mod(p**(d-1),F)
    w=prefix_for(p,z,Q,2)[-1]
    assert all(int(c)%p==0 for c in w.coeffs())
    A=nmod_poly([int(c)//p for c in w.coeffs()],p)
    D=sum(pow(i,-2,p)*x.pow_mod(i,F) for i in range(1,p))
    H=prefix_for(p,y,F,1)
    assert H[-1]==0
    C=x.pow_mod((p**d-1+1-p)%(p**d-1),F)*A%F
    M=[C+h for h in H]
    return x,A,D,M


def square_chi(p,F,A):
    y=A.pow_mod((p**F.degree()-1)//2,F)
    return 0 if y==0 else (1 if y==1 else -1)


def anchor(p,order_,r):
    d=1
    for l,j in factorint(order_).items():
        d*=l**((j+1)//2)
    for e in range(2,11):
        P=p**(e-1)
        L=((p-1)*p+r)*P
        H=L+P
        low=isqrt(L-1)+1
        a=((low+d-1)//d) | 1
        while (s:=a*d)**2<H:
            n=s*s
            K=n.bit_length()-1
            if s%p and n%order_==0 and 3*(1<<K)<=2*n and 4*n<7*(1<<K):
                return s,e
            a+=2
    return None


def midpoint(p,F,o,M,K):
    d=F.degree()
    q=p**(d//2)
    x=nmod_poly([0,1],p)
    beta=x.pow_mod((o+1)//2,F)
    beta_inv=beta.pow_mod(p**d-2,F)
    assert beta*beta%F==x and beta.pow_mod(q,F)==beta_inv
    J=M[(p-1)//2]
    w = J*beta_inv % F
    v = w.pow_mod(q,F)
    u = K*beta_inv*pow(2,-1,p)%F
    t = (w+v)*pow(2,-1,p)%F
    assert v==w-2*u and u.pow_mod(q,F)==-u and t.pow_mod(q,F)==t
    norm = w*v%F
    assert norm==(t*t-u*u)%F
    if K:
        assert norm!=0 and u.pow_mod(q-1,F)==nmod_poly([-1],p)
    elif norm:
        assert square_chi(p,F,J)==1
    return square_chi(p,F,J)


def run():
    pair_count=self_count=0
    stats=[]
    shadow_slices=0
    for p in primerange(5,500):
        X=nmod_poly([0,1],p)
        H=sum(pow(j,-1,p)*X**(j-1) for j in range(1,p))
        formal_shadow=1
        count=0
        for F,_ in H.factor()[1]:
            d=F.degree()
            if F==X-1 or not has_odd_order(p,F):
                continue
            z,Q=teich(p,F,2)
            a,A,D,M=digit_data(p,F,z,Q)
            b,B,E,N=digit_data(p,F,z.pow_mod(p**d-2,Q),Q)
            assert a*b%F==1
            K=A+D+(M[0])
            assert E==b.pow_mod(p,F)*D%F
            assert all((a*N[j]-M[p-1-j]+K)%F==0 for j in range(p))
            pair_count+=p
            if K:
                formal_shadow=formal_shadow*scalar_norm(p,F,(1-a)*K%F)%p
                count+=1
            if d%2 or a.pow_mod(p**(d//2),F)!=b:
                continue
            group=p**d-1
            o=group//(group & -group)
            chi=midpoint(p,F,o,M,K)
            self_count+=1
            a0=None
            if d<=4 and p<160:
                o=order(p,F)
                a0=anchor(p,o,(p-1)//2)

            if a0:
                s,e=a0
                v=direct(p,s*s,e,F,2)
                assert all(int(c)%p==0 for c in v.coeffs())
                Bv=nmod_poly([int(c)//p for c in v.coeffs()],p)
                assert square_chi(p,F,Bv)==chi
            stats.append((p,d,o,bool(K),chi,a0))
        assert pow(formal_shadow,(p-1)//2,p)==1
        shadow_slices += bool(count)
    print("reflection checks:",pair_count,"self-reciprocal controls:",self_count)
    print("zero defects:", [(p,d) for p,d,_,K,_,_ in stats if not K])
    assert pair_count==46778 and self_count==72 and all(K for _,_,_,K,_,_ in stats)
    used=set()
    expected={11:(2,8,10),71:(4,46,70),79:(4,78,78),97:(2,50,1),
              101:(2,26,100),107:(4,43,106),109:(2,49,1),137:(2,41,136),
              149:(4,137,148)}
    for p,d,o,K,chi,a0 in stats:
        if a0 is None or p in used:
            continue
        s,e=a0
        cls=whole_class(p,p-1,s,e)
        assert cls[1:]==expected[p]
        print("whole class",p,s,e,cls)
        used.add(p)
    assert len(used)==9
    print("nonempty Frobenius-stable shadow products:",shadow_slices)
    assert shadow_slices==65

if __name__=="__main__":
    run()
