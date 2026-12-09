from sympy import primerange, n_order, Poly, symbols, resultant

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def rem(a,b,p):
    a=a[:]
    z=pow(b[-1],-1,p)
    while len(a)>=len(b):
        k=len(a)-len(b)
        c=a[-1]*z%p
        for j,t in enumerate(b):
            a[j+k]=(a[j+k]-c*t)%p
        trim(a)
    return a

def mul(a,b,f,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return rem(trim(c),f,p)

def xp(n,f,p):
    a=[1]
    b=rem([0,1],f,p)
    while n:
        if n&1:
            a=mul(a,b,f,p)
        n//=2
        if n:
            b=mul(b,b,f,p)
    return a

def res(a,b,p):
    r=1
    while len(b)>1:
        m,n=len(a)-1,len(b)-1
        if m<n:
            if m*n%2:
                r=-r
            a,b=b,a
            continue
        c=rem(a,b,p)
        if not c:
            return 0
        if m*n%2:
            r=-r
        r=r*pow(b[-1],m-(len(c)-1),p)%p
        a,b=b,c
    return r*pow(b[0],len(a)-1,p)%p if b else 0

def data(p,d):
    b=[pow(j,-1,p) for j in range(1,p-1)]
    x=xp(d,b,p)
    if not x:
        x=[0]
    x[0]=(x[0]-1)%p
    trim(x)
    if not x:
        return 0
    return res(b,x,p)*pow(b[-1],d-(len(x)-1),p)*pow(res(b,[p-1,1],p),-1,p)%p

def check(limit=2001):
    count=good=sing=goodw=0
    w=[]
    z=[]
    for p in primerange(5,60):
        for s in range(3,limit+1,2):
            n=s*s
            q=p
            if q>n:
                continue
            while q*p<=n:
                q*=p
            if n//q!=p-2:
                continue
            d=n
            while d%p==0:
                d//=p
            if d==1:
                inv=True
            else:
                o=int(n_order(p,d))
                inv=o%2==0 and pow(p,o//2,d)==d-1
            u=data(p,d)
            count+=1
            if inv:
                good+=1
                assert u!=0,(p,s,d)
            if not u:
                sing+=1
                z.append((p,s,d))
                continue
            if pow(d*u%p,(p-1)//2,p)==p-1:
                if inv:
                    goodw+=1
                w.append((p,s,d,inv))
    print(count,good,sing,goodw,len(w),w[:20],z[:10])
    if limit==2001:
        assert (count,good,sing,goodw,len(w))==(392,162,10,48,119)

def crosscheck():
    x=symbols('x')
    count=0
    for p in primerange(5,32):
        for d in range(1,42,2):
            if d%p==0:
                continue
            b=Poly(sum(pow(j,-1,p)*x**(j-1) for j in range(1,p-1)),x,modulus=p)
            g=Poly(sum(x**j for j in range(d)),x,modulus=p)
            assert int(resultant(g,b))%p==data(p,d),(p,d)
            count+=1
    assert count==173
    print('independent SymPy resultants',count)

def full_reduced_crosscheck():
    x=symbols('x')
    count=ramified=0
    for p in primerange(5,20):
        for n in range(5,151,4):
            q=p
            if q>n:
                continue
            while q*p<=n:
                q*=p
            if n//q!=p-2:
                continue
            d=n
            a=0
            while d%p==0:
                d//=p
                a+=1
            g=Poly(sum(x**j for j in range(n)),x,modulus=p)
            aa=Poly(sum(pow(j,-1,p)*x**(j*q) for j in range(1,p-1)),x,modulus=p)
            assert int(resultant(g,aa))%p==data(p,d),(p,n)
            count+=1
            ramified+=int(a>0)
    assert (count,ramified)==(14,1)
    print('full reduced resultants',count,'ramified',ramified)

if __name__=='__main__':
    full_reduced_crosscheck()
    crosscheck()
    check()
    assert data(7,289)==6
    assert 289*data(7,289)%7==5
