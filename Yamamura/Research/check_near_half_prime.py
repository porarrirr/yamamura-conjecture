import sympy as S
from sympy.polys.rings import ring
from sympy.polys.domains import GF

cnt=0
for s in range(5,18,2):
    n=s*s
    for p in S.primerange(n//3+1,n//2+1):
        p=int(p)
        R,x=ring('x',GF(p))
        G=sum(x**j for j in range(n))
        A=R.zero
        for k in range(1,n+1):
            if k%p==0:
                A+=pow(k//p,-1,p)*x**k
        res=int(G.resultant(A.rem(G)))%p
        k=n-2*p
        pred=(pow(2,k+2,p)+1)*pow(3*pow(2,n-1,p),-1,p)%p
        assert res==pred,(n,p,res,pred)
        cnt+=1
print('independent resultant cases',cnt,'sympy',S.__version__)
for s,p in [(517311,133805334821),(2882369,4154025525341),(4526531,10244741446169),(5813611,16899036428821),(8249355,34025928957127)]:
    n=s*s
    assert S.isprime(p) and S.legendre_symbol(3*(pow(2,n,p)+1),p)==-1
    assert all(S.legendre_symbol(3*(pow(2,n,int(q))+1),q)!=-1 for q in S.primerange(p+1,n//2+1))
print('5 independent extremal witness checks passed')
