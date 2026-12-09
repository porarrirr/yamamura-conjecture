import argparse
from math import gcd, lcm, isqrt, prod
import sympy as S

X = S.Symbol('X')

def harmonic(m):
    L = lcm(*range(1,m+1))
    return S.Poly(sum((L//j)*X**(j-1) for j in range(1,m+1)), X)

def certificates(m, K):
    P = harmonic(m)
    content, factors = S.factor_list(P)
    deg = m-1
    # log2 L <= 2m, log2 3 < 2; this loose integer bound is easy to audit.
    result = {}
    for a in range(2,K+1):
        for b in range(1,a):
            if gcd(a,b)!=1: continue
            C=1
            for Q,_ in factors:
                A=Q.compose(S.Poly(X**a,X)); B=Q.compose(S.Poly(X**b,X))
                C *= abs(int(A.resultant(B)))
            assert C>0 and C.bit_length() <= (a+b)*deg*(2*m+2*deg)+1
            result[a,b]=C
    return result

def trim(A):
    while A and A[-1]==0: A.pop()
    return A

def gcd_deg(A,B,p):
    A=trim([a%p for a in A]); B=trim([b%p for b in B])
    while B:
        inv=pow(B[-1],-1,p)
        while len(A)>=len(B):
            j=len(A)-len(B); c=A[-1]*inv%p
            for i,b in enumerate(B): A[i+j]=(A[i+j]-c*b)%p
            trim(A)
        A,B=B,A
    return len(A)-1

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--max-band',type=int,default=18); ap.add_argument('--max-prime',type=int,default=151); ap.add_argument('--max-order',type=int,default=101); ap.add_argument('--height',type=int,default=4); args=ap.parse_args()
    ds=list(range(3,args.max_order+1,2))
    cy={d:list(reversed([int(x) for x in S.Poly(S.cyclotomic_poly(d,X),X).all_coeffs()])) for d in ds}
    C={m:certificates(m,args.height) for m in range(2,args.max_band+1)}
    checked=excluded=positive=ratios=0; pos=[]; nontrivial=0; positive_linear=0
    for p0 in S.primerange(5,args.max_prime+1):
        p=int(p0)
        for d in ds:
            if p%d==0 or gcd(p,d)>1: continue
            H={1}; u=p%d
            while u!=1:
                H.add(u); u=u*p%d
            f=len(H)
            pairs=[(a,b) for a,b in C[2] if gcd(a*b,d)==1 and a*pow(b,-1,d)%d in H]
            if not pairs: continue
            for m in range(max(2,f+1),min(p,args.max_band+1)):
                B=[pow(j,-1,p) for j in range(1,m+1)]
                g=gcd_deg(cy[d],B,p)
                checked+=1; ratios+=len(pairs)
                if f>1: nontrivial+=1
                if any(C[m][pair]%p for pair in pairs):
                    excluded+=1; assert g==0,(m,p,d,pairs,g)
                if g>0:
                    positive+=1; pos.append((m,p,d,f,g,pairs))
                    if f==1: positive_linear+=1
                    assert all(C[m][pair]%p==0 for pair in pairs)
    print('certificate count',sum(map(len,C.values())))
    print('finite checks',checked,'ratios',ratios,'nonlinear checks',nontrivial,'excluded',excluded,'positive',positive,'positive linear',positive_linear)
    print('first positive controls',pos[:8])
    # Explicit primitive degree-q roots in the n=q^2 band; the q^2 order is impossible by degree.
    p,n,m=97,961,9
    assert n//p==m and len({pow(p,j,31) for j in range(5)})==5 and pow(p,5,31)==1
    assert 2 in {pow(p,j,31) for j in range(5)}
    assert C[m][2,1]%p!=0
    assert gcd_deg(cy[31],[pow(j,-1,p) for j in range(1,m+1)],p)==0
    assert int(S.n_order(p,961))>m-1
    print('prime-square eligibility example',n,p,m,'certificate residue',C[m][2,1]%p)
    # Independent exact resultant for n=961: avoid degree n by reducing the second polynomial modulo h.
    G=S.Poly.from_list([1]*n,X,modulus=p)
    H=S.Poly.from_list(list(reversed([0]+[pow(j,-1,p) for j in range(1,m+1)])),X,modulus=p)
    R=int(G.resultant(H))%p
    # For e=1, p∤n, n odd, Frobenius permutes roots; modulo squares D class equals n*Res(G,H).
    print('compressed unit residue',R,'Legendre',pow(n*R%p,(p-1)//2,p))
    assert R==80 and pow(n*R%p,(p-1)//2,p)==p-1

def trial_prime(p):
    return p>=2 and all(p%j for j in range(2,isqrt(p)+1))

def mulmod(A,B,H,p):
    out=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):out[i+j]=(out[i+j]+a*b)%p
    trim(out)
    inv=pow(H[-1],-1,p)
    while len(out)>=len(H):
        k=len(out)-len(H);c=out[-1]*inv%p
        for j,h in enumerate(H):out[k+j]=(out[k+j]-c*h)%p
        trim(out)
    return out or [0]

def powerx(d,H,p):
    a=[1];b=mulmod([0,1],[1],H,p)
    while d:
        if d&1:a=mulmod(a,b,H,p)
        d//=2;b=mulmod(b,b,H,p)
    a[0]=(a[0]-1)%p
    return a

def complete(maxm=18):
    tested=0;hits=[];prime_pairs=0;orders=set()
    for m in range(2,maxm+1):
        C=certificates(m,4);g=gcd(C[2,1],C[4,1]);fac={int(k):int(v) for k,v in S.factorint(g).items()}
        assert prod(k**v for k,v in fac.items())==g and all(trial_prime(k) for k in fac)
        for p in fac:
            if p<=m:continue
            prime_pairs+=1
            H=[pow(j,-1,p) for j in range(1,m+1)]
            for f in range(1,m):
                for d0 in S.divisors(2**f-1):
                    d=int(d0)
                    if d<=1 or gcd(p,d)>1:continue
                    if int(S.n_order(p,d))!=f or 2 not in {pow(p,j,d) for j in range(f)}:continue
                    tested+=1;orders.add(d)
                    count=sum(int(S.mobius(d//e))*gcd_deg(H,powerx(e,H,p),p) for e in map(int,S.divisors(d)))
                    assert count>=0 and count%f==0
                    if count:hits.append((m,p,d,f,count))
    print('complete 2-subgroup search: prime-band pairs',prime_pairs,'order checks',tested,'orders',sorted(orders),'hits',hits)
    return hits

if __name__=='__main__':
    main()
    assert complete() == [(5,11,3,2,2),(10,11,3,2,2),(18,47,3,2,2)]
