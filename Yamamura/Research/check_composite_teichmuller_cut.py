from math import lcm, comb
import sympy as S

X=S.Symbol('x')

def vp(x,p):
    a=0
    while x%p==0:
        x//=p; a+=1
    return a

def oddpart(x):
    return x//2**vp(x,2)

def cap(n,q,t):
    u=0
    while q**(u+1)*(q**max(u+1-t,0)+1)<=n:
        u+=1
    return u

def levels(n,d):
    fs=S.factorint(d)
    return {int(q):max(1,int(j)-cap(n,int(q),max([0]+[
        vp(int(l)-1,int(q)) for l in fs if l!=q]))) for q,j in fs.items()}

def check():
    rows=positives=oddrows=0
    for n in (9,25,49,81,225):
        L=lcm(*range(1,n+1))
        A=S.Poly(L+sum((L//i)*X**i for i in range(1,n+1)),X)
        for d in S.divisors(n):
            if d==1:continue
            R=int(S.resultant(S.Poly(S.cyclotomic_poly(d,X),X),A))
            assert R>0
            for p in S.primerange(3,350):
                p=int(p); rows+=1
                if R%p:continue
                positives+=1; v=vp(R,p)
                if v%2==0:continue
                oddrows+=1
                for q,k in levels(n,d).items():
                    if p!=q:
                        assert pow(p,oddpart(q-1),q**k)==1,(n,d,p,q,k)
    print('actual exact norm rows:', rows,'positive:',positives,'odd:',oddrows)
    n=891**2;q=3;ds=[d for d in S.divisors(n) if d>1]
    high=[d for d in ds if levels(n,d).get(q,0)>=2]
    assert high==[6561,72171,793881],high
    assert 6*2**(n.bit_length()-1)<=4*n<7*2**(n.bit_length()-1)
    p=67;e=3;pe=p**e; m=n//pe;mod=p*p;a=65;z=3147
    assert pow(z,n,mod)==1 and z%p==a and S.n_order(a,p)==33
    assert m==2
    H=S.Poly(X+pow(2,-1,p)*X**2,X,modulus=p)
    assert H.eval(a)%p==0 and H.eval(1)%p!=0
    # Full normalized harmonic sum, independent of the leading-band prefix method.
    val=pe
    power=1
    for i in range(1,n+1):
        power=power*z%mod
        k=vp(i,p)
        if e-k<2:
            val=(val+p**(e-k)*pow(i//p**k,-1,mod)*power)%mod
    assert val==871 and val%p==0 and val%mod!=0
    assert pow(p,oddpart(q-1),q**2)!=1
    print('hard mixed degree',n,'upper cut',high,'p',p,'normalized residue',val)
    # Simultaneous CRT monomial bounds.
    tests=0
    for Q in (((3,2),(5,1)),((3,2),(7,2)),((5,2),(11,2)),((7,2),(13,1)),((3,3),)):
        M=H=1
        for q,k in Q:
            M*=q**k;H*=oddpart(q-1)
        assert sum(all(pow(a,oddpart(q-1),q**k)==1 for q,k in Q)
                   for a in range(M))==H
        for P in (50,100,200,500):
            ps=[p for p in S.primerange(3,P+1)
                if all(pow(int(p),oddpart(q-1),q**k)==1 for q,k in Q)]
            for k in range(1,5):
                assert comb(len(ps)+k,k)<=H*(1+(P**k-1)//(2*M))
                tests+=1
    print('CRT monomial cases:',tests)

if __name__=='__main__':
    check()
