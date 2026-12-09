from math import isqrt

def primes(a,b):
    for p in range(max(2,a),b):
        if all(p%d for d in range(2,isqrt(p)+1)):
            yield p

def resmod(f,g,p):
    f=[x%p for x in f]; g=[x%p for x in g]
    def trim(a):
        while a and a[-1]==0: a.pop()
    trim(f); trim(g); out=1
    while g:
        a,b=len(f)-1,len(g)-1
        if b==0: return out*pow(g[0],a,p)%p
        r=f[:]; inv=pow(g[-1],-1,p)
        while len(r)>=len(g):
            k=len(r)-len(g); c=r[-1]*inv%p
            for j,v in enumerate(g): r[k+j]=(r[k+j]-c*v)%p
            trim(r)
        if not r: return 0
        out=out*pow(g[-1],a-(len(r)-1),p)%p
        if a*b%2: out=-out%p
        f,g=g,r
    return 0

def normalized_harmonic(n,p):
    P=1
    while P*p<=n:P*=p
    h=[0]*(n+1)
    for j in range(1,n+1):
        v=1; k=j
        while k%p==0: k//=p; v*=p
        if v==P:h[j]=pow(k,-1,p)
    return h

def harmonic_unit(m,p):
    h=normalized_harmonic(m,p)
    return resmod([1]*m,h,p),sum(h)%p

def chi(x,p):
    a=pow(x%p,(p-1)//2,p)
    return -1 if a==p-1 else a

def rank(rows):
    basis={}
    for r in rows:
        while r:
            k=r.bit_length()-1
            if k in basis:r^=basis[k]
            else:basis[k]=r;break
    return len(basis)

def main():
    seeds=[25,49,441,841]
    rows=[]; selected=[]; allnegative=None
    for p in primes(842,2000):
        vals=[harmonic_unit(m,p) for m in seeds]
        if any(not R or not Y for R,Y in vals):continue
        chars=[chi(R,p) for R,Y in vals]
        r=sum((c==-1)<<i for i,c in enumerate(chars))
        if rank(rows+[r])>rank(rows):
            rows.append(r); selected.append((p,chars));print('rank row',p,chars,flush=True)
        if all(c==-1 for c in chars):allnegative=p;print('common prime',p,vals,flush=True)
        if rank(rows)==len(seeds) and allnegative:break
    assert rank(rows)==len(seeds) and allnegative
    # Full polynomials, not the compressed resultant formula.
    for m,p,a in [(9,11,1),(9,11,2),(25,7,1),(25,7,2),(49,19,1),(9,13,1),(9,13,2),(5,3,1),(5,3,2)]:
        R,Y=harmonic_unit(m,p); n=m*p**a
        got=resmod([1]*n,normalized_harmonic(n,p),p)
        expected=pow(R,p**a,p)*pow(Y,p**a-1,p)%p
        assert got==expected,(m,p,a,got,expected)
    count=0
    for d in [3,5,7,11,13]:
        for p in primes(max(5,2*d),100):
            m=((3*p*p+2*d-3)//2)**2
            assert 2*p**4<=m<3*p**4 and m%(p-1)==d*d%(p-1) and m%p
            assert m%8==1
            c=((pow(2,m,p)+1)*pow(3,-1,p))%p
            assert c==((pow(2,d*d,p)+1)*pow(3,-1,p))%p
            count+=1
    print('shift controls',count,'full resultant controls',9)
if __name__=='__main__':main()
