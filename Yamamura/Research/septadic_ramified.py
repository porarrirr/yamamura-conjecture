P=7
POS={6:2,42:1,48:1,295:1,299:1,337:1,341:1,2096:1,2390:1,14675:1,16731:1,16735:1,102728:1}
def vp(x):
    assert x
    v=0
    while x%P==0: x//=P;v+=1
    return v

def harmonic_tree():
    nodes=set(range(1,7)) | {7*k+r for k in POS for r in range(7)}
    assert max(nodes)<7**7
    M=7**9; total=0; found={}
    for k in range(1,max(nodes)+1):
        b=vp(k);total=(total+7**(6-b)*pow(k//7**b,-1,M))%M
        if k in nodes:
            assert total
            v=vp(total)-6
            if v>0: found[k]=v
            if v==1 and k%2:
                expected={295:3,299:4,337:5,341:4,14675:4,16731:5,16735:5}
                assert total//7**7%7==expected[k] != 6
    assert found==POS
    print('harmonic nodes checked:',len(nodes),'positive:',found)

def cluster(n):
    a=vp(n); e=0
    while 7**(e+1)<=n:e+=1
    q=7**e; L=7**a
    assert n%4==1 and a>=1 and 6*q<=n<7*q
    def coeffs(K):
        M=7**K; C=[0]*L; C[0]=q%M
        for k in range(1,n+1):
            b=vp(k)
            if e-b<K:C[k%L]=(C[k%L]+7**(e-b)*pow(k//7**b,-1,M))%M
        return C
    K=1
    while True:
        t0=sum(coeffs(K))%7**K
        if t0: t=vp(t0);break
        K+=1
    assert t<=e-a+1
    V=(L-1)*t; M=7**(V+1); C=coeffs(V+1)
    # Multiplication matrix modulo G_L, using X^L=1.
    A=[[ (C[(i-j)%L]-C[(L-1-j)%L])%M for j in range(L-1)] for i in range(L-1)]
    det=1; v=0
    while A:
        size=len(A); entries=[(vp(x),i,j) for i,row in enumerate(A) for j,x in enumerate(row) if x]
        assert entries
        b,i,j=min(entries); A[0],A[i]=A[i],A[0]
        if i:det=-det
        if j:
            for row in A:row[0],row[j]=row[j],row[0]
            det=-det
        p=7**b; pivot=A[0][0]; v+=b;det=det*(pivot//p)%7
        assert v<=V
        mod=M//p; inv=pow(pivot//p,-1,mod)
        A=[[(A[i][j]-(A[i][0]//p*inv%mod)*A[0][j])%M for j in range(1,size)] for i in range(1,size)]
    assert (v,det%7)==(V,1),(n,v,det,V)
    print('cluster norm:',n,'a=',a,'t=',t,'valuation=',v,'unit=',det%7)

if __name__=='__main__':
    harmonic_tree()
    for n in (301,329,2205,108241):cluster(n)
