from math import lcm
P=13

def root(k):
    z=9; m=P
    for _ in range(1,k):
        z=next(z+i*m for i in range(P) if ((z+i*m)**2+(z+i*m)+1)%(m*P)==0)
        m*=P
    return z

def reduced(n,e,k):
    M=P**k; z=root(k)
    ans=P**e%M
    for j in range(min(k,e+1)):
        m=P**(k-j); r=n//P**(e-j)
        r%=3*m
        ans+=P**j*sum(pow(z,i%3,m)*pow(i,-1,m) for i in range(1,r+1) if i%P)
    return ans%M

def direct(n,e,k):
    M=P**k; z=root(k); ans=P**e%M
    for i in range(1,n+1):
        v=0; u=i
        while u%P==0: u//=P; v+=1
        ans+=P**(e-v)*pow(u,-1,M)*pow(z,i%3,M)
    return ans%M

def vp_unit(a):
    if not a:return None
    v=0
    while a%P==0:v+=1;a//=P
    return v,a%P

def band(n):
    e=0;q=1
    while P*q<=n:e+=1;q*=P
    return e,n//q

if __name__=='__main__':
    print('z:', [root(k) for k in (1,2,3)])
    for e in (1,2,3):
        print('e',e,'second-digit', [reduced((39+d)*P**(e-1),e,2)//P for d in range(P)])
        if e>=2:print('third-digit', [reduced((44*P+t)*P**(e-2),e,3)//P**2 for t in range(P)])
    found={}; count=0
    for s in range(3,20001,6):
        if s%13==0:continue
        n=s*s;e,m=band(n)
        if m!=3:continue
        val=vp_unit(reduced(n,e,5)); count+=1
        if val is None: continue
        v,u=val; key=(v,pow(u,6,P)==1)
        found.setdefault(key,(s,n,e,v,u))
    print('square examples',count,found)
    checks=0
    for e in range(1,4):
        q=P**e
        for n in range(3*q,4*q, max(1,q//21)):
            for k in (1,2,3):
                assert reduced(n,e,k)==direct(n,e,k),(n,e,k)
                checks+=1
    print('direct evaluations',checks)
    import sympy as sp
    X=sp.Symbol('X')
    for n in (41,45,49):
        L=lcm(*range(1,n+1)); e,m=band(n)
        G=sp.Poly(sum(X**i for i in range(n)), X)
        A=sp.Poly(L+sum((L//i)*X**i for i in range(1,n+1)),X)
        R=int(G.resultant(A))
        v,u=vp_unit(n*R)
        pred=vp_unit(n*reduced(n,e,5)) if n%3==0 else (0,n%P)
        assert pred is not None and v==pred[0] and pow(u,6,P)==pow(pred[1],6,P),(n,v,u,pred)
        print('exact resultant',n,v,u,pred)
