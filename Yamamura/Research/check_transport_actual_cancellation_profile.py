"""Exact transported old collision ledger and square fresh packet units."""
from math import isqrt, gcd, log, lcm, prod
from flint import nmod_poly
from sympy import primerange, isprime

S=138092796998468805865121295
M=S*S
POOL=(3,5,7,131,211,179)


def poolmod(p):
    return p*lcm(*(p**j-1 for j in range(1,p-1)))


def band(n,p):
    a=int((n.bit_length()-1)*log(2)/log(p))
    P=p**a
    while P>n:P//=p;a-=1
    while P*p<=n:P*=p;a+=1
    return P,a,n//P


def lift(p,old,n,a,b,roots,conductors,want):
    P=p**a
    assert b*P<=n<(b+1)*P<=p*P
    mod=p*p
    K=n//(P//p)
    out=[]
    for x,d in zip(roots,conductors):
        y=pow(x,p,mod)
        assert pow(y,d,mod)==1
        y=pow(y,pow(p,a-1,d),mod)
        power=1
        w=0
        for j in range(1,K+1):
            c=pow(j//p,-1,mod) if j%p==0 else p*pow(j,-1,mod)
            power=power*y%mod
            w=(w+c*power)%mod
        assert w%p==0 and w
        out.append(w//p)
    assert tuple(out)==want
    X=nmod_poly([0,1],p)
    H=X*nmod_poly([pow(i,-1,p) for i in range(1,b+1)],p)
    G=H.gcd(X.pow_mod(old,H)-1)
    if G(1)==0:G//=X-1
    assert G==(X-roots[0])*(X-roots[1])
    d=(X-1)*G
    r,s=divmod(X.pow_mod(old,H*d)-1,d)
    assert not s
    k=old-1-G.degree()
    reg=pow(int(H.leading_coefficient()),(k-r.degree())%(p-1),p)*int(H.resultant(r))%p
    reg=reg*(-1)**(k*H.degree())%p
    u=reg*out[0]*out[1]%p
    return u


def direct_fresh_residues(n,m,q,p):
    P,a,b=band(n,p)
    X=nmod_poly([0,1],p)
    H=nmod_poly([pow(i,-1,p) for i in range(1,b+1)],p)
    total=[]
    for i in (1,2):
        s=m*q**(i-1)
        deg=s*(q-1)
        value=pow(pow(b,-1,p),deg%(p-1),p)
        for f,e in H.factor()[1]:
            O=p**f.degree()-1
            z=X.pow_mod(s%O,f)
            if z==1:
                assert q%p==1
            else:
                # Compute the numerator and denominator of the actual
                # geometric evaluation using residues in the root's field.
                numerator=z.pow_mod(q%O,f)-1
                denominator=z-1
                assert numerator==denominator and denominator
        assert value==1 # even exponent plus actual r≡1 mod p−1
        total.append(value)
    return total


def huge_exact_transfer():
    R=lcm(M,*(poolmod(p) for p in POOL),8)
    P,Q,W,D=131**119195,211**108579,179**112023,2**838360
    low=max(3829*P,2954*Q,2*W,3*D//2+1)
    high=min(3830*P-1,2955*Q-1,3*W-1,7*D//4-1)
    lo=isqrt((low-1)//M)+1
    q=lo+(1-lo)%R
    n=M*q*q
    assert low<n<high and n.bit_length()==838361 and gcd(q,M)==1
    assert q%R==1 and all(n%p for p in (131,211,179))
    # The old stationary part is evaluated on exactly the m-th roots.
    assert lift(131,M,n,119196,29,(58,9),(5,65),(2,69))==60
    assert lift(211,M,n,108580,14,(188,36),(5,105),(200,157))==120
    assert (pow(2,M,179)+1)*pow(3,-1,179)%179==159
    assert pow(159,89,179)==178
    for p in POOL:
        # q≡1 mod p−1 makes even the b leading-scale correction
        # equal one, independently of the simpler squareclass formula.
        assert direct_fresh_residues(n,M,q,p)==[1,1]
    print("actual composite inflation degree bits",n.bit_length(),
          "old ledger 60,120,159; all fresh odd-place residues 1 at",POOL,
          "inflation AP bits",R.bit_length(),flush=True)



def exact_prime_fixture():
    m,q=25,1115084881
    n=m*q*q
    fs={2:4,3:4,5:1,7:1,13:1,31:1,61:1}
    assert prod(p**e for p,e in fs.items())==q-1 and all(map(isprime,fs))
    assert any(pow(a,q-1,q)==1 and
               all(gcd(pow(a,(q-1)//r,q)-1,q)==1 for r in fs) for a in range(2,80))
    D=1<<(n.bit_length()-1)
    assert 6*D<4*n<7*D and q%7440==1 and q%902==9
    x=2**m
    vals=[1,1]
    for j in range(1,5):
        y=x**(3**(j-1))
        vals[(j-1)//2]*=y*y-y+1
    rows=[]
    for r in (83,23):
        assert isprime(r) and band(n,r)[2]==2
        a,b,c=[(pow(2,m*q**i,r)+1)%r for i in range(3)]
        old=a*pow(3,-1,r)%r
        u,v=b*pow(a,-1,r)%r,c*pow(b,-1,r)%r
        assert (u,v)==tuple(t%r for t in vals)
        def neg(w):
            j=pow(w,(r-1)//2,r)
            assert j in (1,r-1)
            return int(j==r-1)
        rows.append((neg(old),neg(u),neg(v)))
    assert rows==[(0,1,0),(0,1,1)]
    for p in (3,5):
        assert direct_fresh_residues(n,m,q,p)==[1,1]
    # Unramified old Band-2 at 3: the value at -2=1
    # of G_m is m mod 3, and the denominator 2^24 is square.
    assert band(n,3)[2]==2 and m%3==1
    print("certified prime inflation",q,"degree",n,
          "fresh rank rows",rows,"old/full local squares at 3",flush=True)


def trace_form_controls():
    # Direct finite-field Gram matrices, with no use of the norm
    # formula for their determinants. For n=25,p=3 the two
    # individually nonsquare fresh packets form one split block.
    for m,q,p in [(1,5,3),(1,7,3),(1,13,3)]:
        n=m*q*q
        P,a,b=band(n,p)
        d=n-m
        assert d%8==0 and n%p
        for weight in (0,1):
            terms={}
            for k in range(1,b+1):
                x=pow(k,-1,p)
                terms[k*P]=(terms.get(k*P,0)+x)%p
                if weight:terms[k*P+1]=(terms.get(k*P+1,0)-x)%p
            T=[(n*sum(c for j,c in terms.items() if (i+j)%n==0)-
                m*sum(c for j,c in terms.items() if (i+j)%m==0))%p
               for i in range(2*d-1)]
            G=[[T[i+j] for j in range(d)] for i in range(d)]
            det=1
            for i in range(d):
                j=next(k for k in range(i,d) if G[k][i])
                if i!=j:G[i],G[j]=G[j],G[i];det=-det
                u=G[i][i]
                h=pow(u,-1,p)
                det=det*u%p
                a=G[i]
                for j in range(i+1,d):
                    c=h*G[j][i]%p
                    if c:
                        r=G[j]
                        for k in range(i+1,d):r[k]=(r[k]-c*a[k])%p
            assert pow(det,(p-1)//2,p)==1
            print("direct fresh trace Gram",n,weight,p,"rank",d,"det",det,flush=True)


def all_weights_small_controls():
    # Every mark here checks the actual resultant of the bounded-degree
    # weight against the fresh conductor. Some minus packets are
    # nonsquares separately; their even-length product must be square.
    found=False
    p=3
    for q in [311,313]:
        eps=1 if q==313 else -1
        assert isprime(q) and q%312==eps%312
        polys=[]
        for d in (q-1,q*(q-1)):
            A=nmod_poly([0]*(d+1),p)
            stride=d//(q-1)
            for i in range(q):A[i*stride]=1
            polys.append(A)
        for row in ([1,1],[1,0,1],[2,2,0,1],[0,2,2,0,1],[0,0,2]):
            H=nmod_poly(row,p)
            raw=[int(B.resultant(H)) for B in polys]
            assert all(raw) and raw[0]*raw[1]%p==1
            c=next(a for a in row if a%p)
            assert raw==[1,1] if eps==1 else all(v==row[-1]*pow(c,-1,p)%p for v in raw)
            if eps==-1 and raw==[2,2]:found=True
        print("actual weighted norm products, q",q,"five bounded weights erased",flush=True)
    assert found

if __name__=="__main__":
    huge_exact_transfer()
    exact_prime_fixture()
    trace_form_controls()
    all_weights_small_controls()
