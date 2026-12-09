from math import comb

def mul(a,b,M):
    n=len(a); c=[0]*n
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[(i+j)%n]=(c[(i+j)%n]+x*y)%M
    return c

def power(a,k,M):
    b=[1]+[0]*(len(a)-1)
    for _ in range(k): b=mul(b,a,M)
    return b

def sub(a,b,M): return [(x-y)%M for x,y in zip(a,b)]
def add(a,b,M): return [(x+y)%M for x,y in zip(a,b)]

def subst(a,k):
    n=len(a); b=[0]*n
    for i,x in enumerate(a): b[i*k%n]+=x
    return b

def vpi(a,q):
    M=q**4; e=q-1
    c=[(a[i]-a[e])%M for i in range(e)]
    d=[sum(c[j]*comb(j,i) for j in range(i,e))%M for i in range(e)]
    def vp(x):
        if not x:return 4
        k=0
        while x%q==0:k+=1;x//=q
        return k
    return min(e*vp(x)+i for i,x in enumerate(d))

def check(q):
    n=q*q; M=q**4; A=[q*q]+[0]*(n-1)
    for j in range(1,n+1):
        t=j; k=0
        while t%q==0:t//=q;k+=1
        A[j%n]=(A[j%n]+q**(2-k)*pow(t,-1,M))%M
    a=[sum(A[i::q])%M for i in range(q)]
    w=[1]+[0]*(n-1)
    for k in range(q):w=mul(w,subst(A,1+k*q),M)
    for r in range(1,q):assert len({w[r+j*q] for j in range(q)})==1
    b=[w[j*q] for j in range(q)]
    a=power(a,q,M)
    count=0
    for x in range(1,q):
        X=subst(a,x); Y=subst(a,-x)
        for z in range(1,q):
            Z=subst(b,z); W=subst(b,-z)
            T=sub(mul(X,Y,M),mul(Z,W,M),M)
            S=sub(add(X,Y,M),add(Z,W,M),M)
            assert vpi(T,q)==3*(q-1)+2
            assert vpi(S,q)==3*(q-1)+2
            assert vpi(sub(X,Z,M),q)==2*(q-1)+1
            count+=1
    return count

if __name__=='__main__':
    print('q-local trace, product and complex checks:',sum(check(q) for q in (5,7,11,13)))
    expected=[(1,1),(10,1),(1,10),(10,10)]
    for r in range(1,5):
        p=11; a=9
        U=(pow(a,r,p)-1)*pow(a-1,-1,p)%p
        V=(pow(a,r*r,p)-1)*pow(pow(a,r,p)-1,-1,p)%p
        assert (pow(U,5,p),pow(V,5,p))==expected[r-1]
        print(r,U,V,pow(U,5,p),pow(V,5,p))
