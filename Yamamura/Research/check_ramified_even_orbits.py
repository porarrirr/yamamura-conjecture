import math
import warnings
import sympy as sp
warnings.filterwarnings('ignore', category=sp.utilities.exceptions.SymPyDeprecationWarning)
x=sp.Symbol('x')
SEEDS={(13,8):105,(13,11):4223457,(17,7):2025,(17,11):947709,(17,12):59865,(19,6):115,(29,20):16905,(29,21):5261432109129303008257629}
def power(f,e,p):
    a=sp.Poly(x,x,modulus=p)%f; r=sp.Poly(1,x,modulus=p)
    while e:
        if e&1:r=r*a%f
        a=a*a%f;e//=2
    return r

def factors(p,b):
    H=sp.Poly(sum(pow(k,-1,p)*x**(k-1) for k in range(1,b+1)),x,modulus=p)
    c,fs=sp.factor_list(H);prod=sp.Poly(c,x,modulus=p);one=sp.Poly(1,x,modulus=p);X=sp.Poly(x,x,modulus=p)
    for f,e in fs:
        prod*=f**e;d=f.degree()
        assert power(f,p**d,p)==X%f
        for q in sp.factorint(d):assert sp.gcd(f,power(f,p**(d//q),p)-X)==one
    assert prod==H
    return H,fs

def odd_order(f,p):
    v=p**f.degree()-1;v//=v&-v
    return power(f,v,p)==sp.Poly(1,x,modulus=p)

def coeffs(n,p,K):
    e=0;q=1
    while q*p<=n:q*=p;e+=1
    M=p**K;out=[q%M]
    for k in range(1,n+1):
        u=k;v=0
        while u%p==0:u//=p;v+=1
        out.append((p**(e-v)*pow(u,-1,M))%M)
    return e,out

def val(v,p,K):
    if not v:return K
    k=0
    while v%p==0:v//=p;k+=1
    return k

def identity_check(n,p,a):
    K=12; M=p**K;e,cs=coeffs(n,p,K);t=val(sum(cs)%M,p,K);assert t<K
    actual=0
    for j in range(1,a+1):
        q=p**j;r=q//p;E=q-r;A=[0]*q
        for k,c in enumerate(cs):A[k%q]=(A[k%q]+c)%M
        for i in range(E,q):
            for l in range(p-1):A[i-E+l*r]=(A[i-E+l*r]-A[i])%M
        B=[sum(A[k]*math.comb(k,i) for k in range(i,E))%M for i in range(E)]
        w=min(E*val(c,p,K)+i for i,c in enumerate(B)); assert w<E*K
        assert w==min(E*t,E*(e+a-2*j)+q),(n,p,j,w,t)
        actual+=w
    assert actual%2==min(a,max(0,(t-(e-a))//2))%2
    return t,actual

def main():
    bands=0
    for p in sp.primerange(3,32):
        new=[]
        for b in range(1,p):
            H,fs=factors(p,b);bands+=1
            if H.eval(1)%p==0:continue
            odd=[f for f,e in fs if odd_order(f,p)]
            if odd and all(f.degree()%2==0 for f in odd):
                new.append(b);d=SEEDS[p,b];h=0;q=1
                while q*p<=d:h+=1;q*=p
                assert d//q==b and d%p and d*p%4==1
                assert any(power(f,d,p)==sp.Poly(1,x,modulus=p) for f in odd)
        assert new==[b for pp,b in SEEDS if pp==p],(p,new)
    count=0
    for p in [3,5,7,11,13,19]:
        for n in range(3,250,2):
            if n%p:continue
            a=0;d=n
            while d%p==0:a+=1;d//=p
            identity_check(n,p,a);count+=1
    for n,p in [(693,11),(1221,11),(1365,13),(2185,19),(1247,43)]:identity_check(n,p,1);count+=1
    H,fs=factors(11,5); assert H.eval(1)%11 and all(f.degree()%2==0 or f==sp.Poly(x-4,x,modulus=11) for f,e in fs);assert pow(4,5,11)==1
    H,fs=factors(11,10); assert H.eval(1)%11==0 and all(f.degree()%2==0 or f==sp.Poly(x-1,x,modulus=11) for f,e in fs)
    _,cs=coeffs(111,11,3);assert (sum(cs)-cs[0])%1331==858
    print('factor audits',bands,'strict band additions',len(SEEDS),'identity norm checks',count)
if __name__=='__main__':main()
