"""Replay ramified even-orbit parity; Python 3.13, SymPy, NumPy."""
import sympy as s
import numpy as np

x=s.Symbol('x')

def band(m,p):
    h=0;b=m
    while b>=p:
        h+=1;b//=p
    return h,b

def singular(m,p):
    assert s.isprime(p) and m%2 and m%p
    h,b=band(m,p)
    H=s.Poly(sum(pow(k,-1,p)*x**k for k in range(1,b+1)),x,modulus=p)
    G=s.Poly(sum(x**k for k in range(m)),x,modulus=p)
    g=s.gcd(G,H).monic()
    fs=s.factor_list(g)[1]
    assert all(e==1 for _,e in fs)
    assert H.eval(1)%p!=0
    assert all(f.degree()%2==0 for f,_ in fs)
    return h,b,g.as_expr(),[f.degree() for f,_ in fs]

def coefficients(n,p,precision):
    e,_=band(n,p);M=p**precision
    out=[p**e%M]+[0]*n
    for k in range(1,n+1):
        u=k;v=0
        while u%p==0:u//=p;v+=1
        out[k]=p**(e-v)*pow(u,-1,M)%M
    return out

def direct_valuation(n,p,precision):
    # Exact multiplication matrix mod p^precision in Z[X]/G_n.
    # Eliminate unit pivots, then divide the remaining block by p.
    # If precision runs out with a nonempty block, refuse a valuation claim.
    M=p**precision
    assert M*M+M<2**63
    c=coefficients(n,p,precision)
    v=np.array([c[0]+c[n]]+c[1:n],dtype=np.int64)%M
    A=np.empty((n-1,n-1),dtype=np.int64)
    for j in range(n-1):
        r=np.roll(v,j)
        A[:,j]=(r[:-1]-r[-1])%M
    val=0;profile=[];rank=0
    while len(A):
        if M==1:raise ValueError('insufficient p-adic precision')
        nz=np.flatnonzero(A[:,0]%p)
        if not len(nz):
            cols=np.flatnonzero(np.any(A%p!=0,axis=0))
            if not len(cols):
                assert np.all(A%p==0)
                profile.append(rank);rank=0
                val+=len(A);A=A//p;M//=p
                continue
            j=int(cols[0]);A[:,[0,j]]=A[:,[j,0]]
            nz=np.flatnonzero(A[:,0]%p)
        i=int(nz[0]);A[[0,i],:]=A[[i,0],:]
        mul=(A[1:,0]*pow(int(A[0,0]),-1,M))%M
        A=(A[1:,1:]-mul[:,None]*A[0,1:])%M
        rank+=1
    profile.append(rank)
    return val,profile

def main():
    for m,p in [(63,11),(105,13),(115,19)]:
        h,b,g,ds=singular(m,p)
        assert ds==[2]
        assert m*p%4==1
        print('singular',m,p,h,b,g,ds)
    for m in [17,19]:
        for r in range(1,m):
            f=int(s.n_order(r,m))
            assert (f%2==1)==(r==1 if m==17 else pow(r,9,19)==1)
    # Full-degree independent determinant, not just a leading-band gcd.
    n,p=693,11
    val,profile=direct_valuation(n,p,4)
    e,_=band(n,p)
    D=1-e*(n-1)+val
    assert val%2==0 and D%2==1
    print('direct',n,p,val,profile,D)

if __name__=='__main__':main()
