from math import gcd, isqrt
from sympy import Poly, Symbol, divisors, factorint


def cube(n):
    lo, hi = 0, 1
    while hi**3 <= n:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def params(n, h):
    m = n//h
    u = cube(h//(2*m))
    if not u:
        return None
    A, C, T = m*u*u, 2*u, 3*m*u-1
    return A, C, T, 2*A


def bound(n, h):
    v = params(n,h)
    if v is None:
        return h-1
    A,C,T,D = v
    return min(h-1,(A-1+h*T)//D)


def rectangular(n,h):
    A=min(h,cube(n*h//2)); C=h//A; B=(4*A-1)//C+1
    return min(h-1,(A-1+h*(B-1)+n*(C-1))//(2*A))


def prime(p):
    return p>1 and (p==2 or p%2==1 and all(p%d for d in range(3,isqrt(p)+1,2)))


def check_order(p,h,f):
    assert gcd(p,h)==1 and pow(p,f,h)==1
    assert all(pow(p,f//q,h)!=1 for q in factorint(f))


def nullvector(M,p):
    M=[list(row) for row in M]; N=len(M[0]); r=0; piv=[]
    for j in range(N):
        i=next((i for i in range(r,len(M)) if M[i][j]%p),None)
        if i is None: continue
        M[r],M[i]=M[i],M[r]
        v=pow(M[r][j]%p,-1,p); M[r]=[x*v%p for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][j]:
                v=M[i][j]; M[i]=[(x-v*y)%p for x,y in zip(M[i],M[r])]
        piv.append(j); r+=1
        if r==len(M): break
    free=next(j for j in range(N) if j not in piv)
    v=[0]*N; v[free]=1
    for i,j in enumerate(piv): v[j]=-M[i][free]%p
    return v


def auxiliary(n,h,p):
    m=n//h; A,C,T,D=params(n,h)
    mons=[(a,b,c) for a in range(A) for c in range(C) for b in range(T-m*c+1)]
    M=[[0]*len(mons) for j in range(D) for _ in range(A+j)]
    for j,mon in enumerate(mons):
        P={mon:1}; off=0
        for i in range(D):
            for (a,b,c),v in P.items():
                if c==0: M[off+a][j]=(M[off+a][j]+v)%p
            off+=A+i
            Q={}
            def add(key,v): Q[key]=(Q.get(key,0)+v)%p
            for (a,b,c),v in P.items():
                add((a,b,c),(a+h*b)*v)
                add((a+1,b,c),-(a+h*b)*v)
                if c:
                    add((a+1,b,c-1),c*v)
                    add((a+1,b+m,c-1),-c*v)
            P={k:v for k,v in Q.items() if v}
    v=nullvector(M,p)
    assert all(sum(x*y for x,y in zip(row,v))%p==0 for row in M)
    X=Symbol('X'); x=Poly(X,X,modulus=p)
    f=1+sum((pow(i,-1,p)*x**i for i in range(1,n+1)),Poly(0,X,modulus=p))
    psi=Poly(0,X,modulus=p); powers=[f**c for c in range(C)]
    for (a,b,c),z in zip(mons,v):
        if z: psi+=z*x**(a+h*b)*powers[c]
    assert not psi.is_zero and psi.degree()<=A-1+h*T
    g=f.gcd(sum((x**i for i in range(h)),Poly(0,X,modulus=p)))
    assert psi.rem(g**D).is_zero
    return g.degree()


def main():
    cells=0
    for n in range(3,801):
        for h in divisors(n)[1:]:
            v=params(n,h)
            if v is None: continue
            A,C,T,D=v; m=n//h
            assert A*C<=h and D<=n and T>=m*(C-1)
            assert A*(C*(T+1)-m*C*(C-1)//2)>A*D+D*(D-1)//2
            cells+=1
    print('parameter cells',cells)
    tests=[(27,27,31),(81,27,83),(81,27,89),(125,25,127),(135,45,137)]
    positives=[(27,9,2371),(81,27,109),(125,25,191),(135,45,631),(99,33,331)]
    for n,h,p in tests+positives:
        degree=auxiliary(n,h,p)
        if (n,h,p) in positives:
            assert degree==1
        print('auxiliary',n,h,p,'gcd degree',degree)
    q,r=67,1229; s=q*r; n=s*s; h=q*q*r; p=78094984867; f=678777
    assert all(prime(x) for x in (q,r,p)) and p>n
    k=n.bit_length()-1; assert 3*2**(k-1)<=n<7*2**(k-2)
    check_order(p,h,f); check_order(p,q*r,f//q)
    assert h//gcd(h,pow(p,f//q,h)-1)==q and (q+1)*f<=n
    assert bound(n,h)==636561 < f <= rectangular(n,h)==794350
    assert f<=bound(n,n)==6769838
    print('strict actual-support exclusion',s,n,h,p,f,bound(n,h),rectangular(n,h),bound(n,n))


if __name__=='__main__': main()
