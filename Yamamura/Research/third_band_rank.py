from math import gcd

CS = (3,5,7,11,13,17,23,31,37,47)
PS = (13,71,25453,199,79,103,139,27901,6217,283)

def K(n):
    a,b=2,-3
    for _ in range(1,n): a,b=b,-3*b-12*a
    num=2**n*(3**n+1)-b
    assert num%11==0
    return num//11

def prime(p):
    return p>1 and all(p%d for d in range(2,1+int(p**0.5)))

def char(a,p):
    r=pow(a%p,(p-1)//2,p)
    return -1 if r==p-1 else r

def norm_g(n,p):
    # Direct multiplication of G_n in F_p[X]/(X^2+3X/2+3).
    a,b=0,0
    for _ in range(n): a,b=(1-3*b)%p,(a-3*pow(2,-1,p)*b)%p
    return (a*a-3*pow(2,-1,p)*a*b+3*b*b)%p

def lucas_norm(n,p):
    a,b=2,-3
    for _ in range(1,n): a,b=b,(-3*b-12*a)%p
    return ((pow(2,n,p)*(pow(3,n,p)+1)-b)*pow(11*pow(2,n-1,p),-1,p))%p

def det(M,p):
    d=1
    for j in range(len(M)):
        k=next((k for k in range(j,len(M)) if M[k][j]%p),None)
        if k is None:return 0
        if k!=j:M[k],M[j]=M[j],M[k];d=-d
        t=M[j][j]%p;d=d*t%p; inv=pow(t,-1,p)
        for k in range(j+1,len(M)):
            q=M[k][j]*inv%p
            if q:
                for i in range(j+1,len(M)): M[k][i]=(M[k][i]-q*M[j][i])%p
    return d%p

def full_resultant(n,p):
    # Multiplication by normalized p^E F_n in basis 1,...,X^(n-2) mod G_n.
    q=1
    while q*p<=n:q*=p
    coeff=[q%p]
    for k in range(1,n+1):
        a,b=q,k; g=gcd(a,b);a//=g;b//=g
        coeff.append(a*pow(b,-1,p)%p)
    d=n-1;M=[[0]*d for _ in range(d)]
    for j in range(d):
        for k,a in enumerate(coeff):
            i=(j+k)%n
            if i==d:
                for t in range(d):M[t][j]=(M[t][j]-a)%p
            else:M[i][j]=(M[i][j]+a)%p
    return det(M,p)

if __name__=='__main__':
    ks=[K(c*c) for c in CS]
    for i,p in enumerate(PS):
        assert prime(p)
        assert ks[i]%p==0 and ks[i]%(p*p)!=0
        assert all(k%p for j,k in enumerate(ks) if j!=i)
    print('private-prime rank:',len(CS))
    checks=full=transfer=ramified=0
    for p in range(5,150):
        if not prime(p) or p in (11,13):continue
        for n in range(1,301,4):
            assert norm_g(n,p)==lucas_norm(n,p);checks+=1
        for e in (1,2):
            q=p**e
            for n in range(3*q+(1-3*q)%4, min(4*q,105),4):
                assert full_resultant(n,p)==pow(pow(3,-1,p),n-1,p)*lucas_norm(n,p)%p
                full+=1;ramified+=int(n%p==0)
        for h in (1,2,3):
            q=p**(8*h)
            for c,k in zip(CS,ks):
                s=7*(q-1)//4+c;n=s*s
                assert s%2==1 and 3*q*q<=n<4*q*q
                assert (n-c*c)%(p*p-1)==0
                # Verify actual exponent by reduction in the quadratic algebra.
                assert norm_g(n%(p*p-1),p)==k*pow(pow(2,-1,p),c*c-1,p)%p if n%(p*p-1) else k%p==0
                transfer+=1
    print('Lucas checks:',checks,'full resultants:',full,'ramified:',ramified,'tower checks:',transfer)
