"""Exact finite-field checks; the proof is the matrix-rank argument, not enumeration."""
from sympy import isprime, primerange, n_order, __version__
from sympy.polys.galoistools import gf_gcd, gf_pow_mod, gf_sub
from sympy.polys.domains import ZZ

EXAMPLES = [(13,10,822557039),(19,7,2342959),(31,7,40373093),
            (43,7,119612113),(53,6,10000453),(151,4,25667)]

def parameters(q,a,p):
    n=q**a; b=int(n_order(p,q)); t=0; v=p**b-1
    while v%q==0: t+=1; v//=q
    Q=q**max(0,a-t); pe=p
    while pe*p<=n: pe*=p
    m=n//pe
    return n,b,t,Q,m

def primitive_gcd_degree(q,n,p,m):
    if m==1: return 0
    h=[pow(j,-1,p) for j in range(m,0,-1)]
    def degree(k):
        return len(gf_gcd(h,gf_sub(gf_pow_mod([1,0],k,h,p,ZZ),[1],p,ZZ),p,ZZ))-1
    return degree(n)-degree(n//q)

def rank(rows,p):
    A=[r[:] for r in rows]; k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A)) if A[i][j]%p),None)
        if i is None: continue
        A[i],A[k]=A[k],A[i]; inv=pow(A[k][j],-1,p)
        A[k]=[x*inv%p for x in A[k]]
        for i in range(k+1,len(A)):
            v=A[i][j]; A[i]=[(x-v*y)%p for x,y in zip(A[i],A[k])]
        k+=1
        if k==len(A): break
    return k

def main():
    for i,(q,a,p) in enumerate(EXAMPLES):
        assert isprime(q) and isprime(p)
        n,b,t,Q,m=parameters(q,a,p)
        old=b*Q+(Q*Q+1)//2; new=Q*(Q+b-1)+1
        assert b>=3 and old<=m<new and m*m<n
        if i<3: assert primitive_gcd_degree(q,n,p,m)==0
        print(q,a,p,b,t,Q,m,old,new,flush=True)
    count=hits=0
    for q in primerange(3,40):
        q=int(q); a=1
        while q**a<=1000:
            for p in primerange(2,q**a+1):
                p=int(p)
                if p==q: continue
                n,b,t,Q,m=parameters(q,a,p)
                d=primitive_gcd_degree(q,n,p,m); count+=1
                if d:
                    hits+=1
                    assert b>=3 and m>=Q*(Q+b-1)+1 and 4*t>3*a
            a+=1
    print('primitive gcd checks',count,'hits',hits,flush=True)
    count=0
    for p in (11,17,31,53):
        for Q in range(1,8):
            for K in range(1,8):
                for s in range(Q):
                    if Q*K+s>=p: continue
                    A=[[pow(r+j*Q,-1,p) for j in range(K)] + [pow(r+K*Q,-1,p) if r<=s else 0] for r in range(1,Q+1)]
                    assert rank([r[:-1] for r in A],p)==min(Q,K)
                    assert rank(A,p)>=min(Q,K)
                    count+=1
    print('mixed rank checks',count,'SymPy',__version__)
if __name__=='__main__': main()
