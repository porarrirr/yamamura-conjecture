P=13
MOD=P*P
CUBICS={4:(4,2,-3,1),10:(4,-4,2,1)}
def mul(a,b,g,mod=MOD):
    d=len(g)-1; c=[0]*(2*d-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): c[i+j]=(c[i+j]+u*v)%mod
    for i in range(2*d-2,d-1,-1):
        for j in range(d): c[i-d+j]=(c[i-d+j]-c[i]*g[j])%mod
    return tuple(c[:d])
def power(a,k,g,mod=MOD):
    out=(1,)+(0,)*(len(g)-2)
    while k:
        if k&1:out=mul(out,a,g,mod)
        a=mul(a,a,g,mod); k//=2
    return out
def add(a,b,mod=MOD):return tuple((u+v)%mod for u,v in zip(a,b))
def scale(a,k,mod=MOD):return tuple(u*k%mod for u in a)
def h(m,g,r,e):
    w=power((0,1,0),P**3,g); assert power(w,549,g)==(1,0,0)
    a=(P if e==1 else 0,0,0)
    for k in range(1,m+1):a=add(a,scale(power(w,P*k,g),pow(k,-1,MOD)))
    for i in range(1,P*m+r+1):
        if i%P:a=add(a,scale(power(w,i,g),P*pow(i,-1,P)))
    assert all(x%P==0 for x in a)
    return tuple(x//P for x in a)
def direct(n,e,g):
    z=power((0,1,0),P**3,g); a=(pow(P,e,MOD),0,0)
    powers=[(1,0,0)]
    for j in range(1,549):powers.append(mul(powers[-1],z,g))
    for j in range(1,n+1):
        k=j; v=0
        while k%P==0:k//=P;v+=1
        if e-v<2:a=add(a,scale(powers[j%549],P**(e-v)*pow(k,-1,MOD)))
    assert all(x%P==0 for x in a)
    return tuple(x//P for x in a)
if __name__=='__main__':
    for m,g in CUBICS.items():
        for e in (1,2):
            vals=[h(m,g,r,e) for r in range(13)]
            assert all(any(v) for v in vals)
            print(m,e,vals)
    import sympy as sp
    x=sp.Symbol('x')
    for m,g in CUBICS.items():
        factors=sp.factor_list(sum(pow(k,-1,P)*x**k for k in range(1,m+1)),modulus=P)[1]
        for f,j in factors:
            G=sp.Poly(f,x,modulus=P); d=G.degree()
            if G.eval(0)==0: continue
            coeff=tuple(int(v) for v in reversed(G.all_coeffs())); a=(0,1)+(0,)*(d-2)
            assert G.is_irreducible
            order=P**d-1
            for q in sp.factorint(order):
                while order%q==0 and power(a,order//q,coeff,P)==(1,)+(0,)*(d-1):order//=q
            print(m,coeff,order)
            assert order==549 if coeff==g else order%2==0
    count=0
    for s in range(183,100000,366):
        if s%P==0:continue
        n=s*s;e=0
        while P**(e+1)<=n:e+=1
        m,r=divmod(n//P**(e-1),P)
        if m not in CUBICS:continue
        g=CUBICS[m]
        a=direct(n,e,g)
        b=h(m,g,r,e)
        xpow=power((0,1,0),P**((e-1)%3),g,P)
        expected=(0,0,0)
        for i,c in enumerate(b):expected=add(expected,scale(power(xpow,i,g,P),c,P),P)
        assert a==expected,(s,n,e,m,r,a,expected)
        print('direct',s,n,e,m,r,a)
        count+=1
        if count==2:break
    assert count==2
    print('direct checks',count)
