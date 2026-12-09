import math
import sympy as sp

K = {pow(5,k,18):k for k in range(6)}

def phi2(r, even=False):
    num=den=1
    for d in sp.divisors(r):
        mu=int(sp.mobius(r//d))
        z=2**int(d)+(1 if even else -1)
        if mu==1: num*=z
        if mu==-1: den*=z
    assert num%den==0
    return num//den

def odd_sign(r):
    f=sp.factorint(r)
    a=f.pop(3,0)
    if a>=2: return 1
    if not f: return -1 if a==1 else 1
    squarefree=all(e==1 for e in f.values())
    if any(K[q%18]%3==0 for q in f): E=0
    else: E=int(sum((e-2)*(K[q%18]%3) for q,e in f.items())%3!=0)
    return (-1)**(E+squarefree)

def even_sign(r, negative_shift=False):
    f=sp.factorint(r)
    assert r>1 and r%2 and 3 not in f
    mask=1
    for q,a in f.items():
        k=K[q%18]
        def rot(m,j):
            j%=6
            return ((m<<j)|(m>>(6-j)))&63
        mask=rot(mask,(a-1)*k)^rot(mask,a*k)
    E=(mask&7).bit_count()%2
    S=all(a==1 for a in f.values())
    return (-1)**(E+(S and not negative_shift))

def primitive_part(r, even):
    B=phi2(r,even); P=max(sp.factorint(r)); u=r
    while u%P==0: u//=P
    order=u*(2 if even else 1)
    if pow(2,order,P)==1 and all(pow(2,order//int(l),P)!=1 for l in sp.factorint(order)):
        assert B%P==0 and B%(P*P)!=0
        B//=P
    return B

def choose_minus(s):
    # r and order choices for n=s^2 == -9 mod r; None is the stated exception.
    if s%3==0: return 3,(False,)
    D=(s*s+9)//2
    f=sp.factorint(D)
    for q in f:
        k=K[q%18]
        if k in (0,3): return q,(False,)
        if k in (4,5): return q,(True,)
    # All remaining prime factors have class 1 or 2; their weighted sum is odd.
    one=[q for q in f if K[q%18]==1]
    two=[q for q in f if K[q%18]==2]
    assert one
    if two: return one[0]*two[0],(False,True)
    for q in one:
        if f[q]>=3: return q**3,(False,True)
    if len(one)>=3: return math.prod(one[:3]),(False,True)
    if len(one)==2:
        assert sorted(f.values())==[1,2]
        return D,(False,True)
    assert len(one)==1 and f[one[0]]==1 and D%18==5
    return None

def hard(n):
    Q=1<<(n.bit_length()-1)
    return 6*Q<=4*n<7*Q

def scan(S=200001,P=100000):
    hits=set(); unique=set(); roots=set(); hardroots=set(); ram=0; examples=[]; counts={}
    for p0 in sp.primerange(5,P+1):
        p=int(p0); o=int(sp.n_order(2,p)); even=o%2==0; r=o//2 if even else o
        if r<=1 or r%2==0 or (even and r%3==0): continue
        ch=int(sp.legendre_symbol(19,p))
        if ch==0: continue
        for sg in (1,-1):
            want=ch*(int(sp.legendre_symbol(2,p)) if even and sg==-1 else 1)
            if want!=-1: continue
            # sign of primitive product is not needed for a particular prime;
            # record both direct witness pool and the provably negative-index subset.
            Bsign=even_sign(r,sg==-1) if even else odd_sign(r)
            q=max(sp.factorint(r)); u=r
            while u%q==0: u//=q
            o0=u*(2 if even else 1)
            if pow(2,o0,q)==1 and all(pow(2,o0//int(l),q)!=1 for l in sp.factorint(o0)):
                Bsign*=int(sp.legendre_symbol(38 if even and sg==-1 else 19,q))
            for t0 in sp.sqrt_mod(sg*9,r,all_roots=True):
                t=int(t0); pe=p; e=1
                while 2*pe<=S*S:
                    L=max(3,math.isqrt(2*pe-1)+1); U=min(S,math.isqrt(3*pe-1))
                    s=L+(t-L)%r
                    if s%2==0: s+=r
                    for s in range(s,U+1,2*r):
                        n=s*s; assert (n-sg*9)%r==0
                        z=3*(pow(2,n,p)+1)%p
                        assert pow(z,(p-1)//2,p)==p-1
                        tup=(s,p,e,sg)
                        if tup in hits: continue
                        hits.add(tup); roots.add(s); ram+=int(s%p==0)
                        if hard(n): hardroots.add(s)
                        # Compare only same-order shifts, not entire earlier PR pools.
                        new=all((n-j)%r for j in range(-4,5)) and (2*n-1)%r and (2*n+1)%r
                        if new: unique.add(s)
                        if hard(n) and new and Bsign==-1 and len(examples)<12: examples.append((s,n,p,e,r,even,sg,z))
                        counts[(even,sg)]=counts.get((even,sg),0)+1
                    pe*=p; e+=1
    return len(hits),len(roots),len(hardroots),len(unique),ram,counts,examples

def direct(n,p):
    q=p
    while q*p<=n: q*=p
    assert 2*q<=n<3*q
    x=sp.Symbol('x')
    # Exact normalized coefficient reduction independent of shift formula.
    terms={}
    for j in range(1,n+1):
        u=j; v=1
        while u%p==0: u//=p; v*=p
        if v==q: terms[(j,)]=pow(u,-1,p)
    A=sp.Poly.from_dict(terms,x,modulus=p)
    G=sp.Poly.from_dict({(j,):1 for j in range(n)},x,modulus=p)
    R=int(G.resultant(A))%p
    expected=pow(2,-(n-1),p)*((pow(2,n,p)+1)*pow(3,-1,p)%p)%p
    assert R==expected
    return R

if __name__=='__main__':
    print('Python/SymPy',__import__('sys').version.split()[0],sp.__version__)
    odd=even=prim=0
    for r in range(3,1002,2):
        B=phi2(r)
        assert int(sp.jacobi_symbol(19,B))==odd_sign(r),(r,B,odd_sign(r))
        odd+=1
        if r%3:
            B=phi2(r,True)
            assert int(sp.jacobi_symbol(19,B))==even_sign(r)
            assert int(sp.jacobi_symbol(38,B))==even_sign(r,True)
            even+=2
        if r<=101:
            for ev in (False,True):
                if ev and r%3==0: continue
                B=phi2(r,ev); PP=primitive_part(r,ev)
                assert B%PP==0
                if B!=PP: assert B//PP==max(sp.factorint(r))
                prim+=1
    print('Jacobi controls',odd,even,'primitive corrections',prim)
    exceptions=[]; chosen=0; dual=0
    for s in range(3,20002,2):
        ans=choose_minus(s); n=s*s
        if ans is None:
            D=(n+9)//2
            assert D%18==5 and sp.isprime(D)
            exceptions.append(s); continue
        r,orders=ans
        assert (n+9)%r==0
        for ev in orders:
            assert (even_sign(r,True) if ev else odd_sign(r))==-1
        if len(orders)==2:
            dual+=1
            q=max(sp.factorint(r)); u=r
            while u%q==0:u//=q
            o=int(sp.n_order(2,q))
            assert not (o==u and o==2*u)
        chosen+=1
    print('minus-nine selection controls',chosen,len(exceptions),dual,'first exceptions',exceptions[:10])
    print('scan',scan())
    small=[]
    for s in range(3,100,2):
        n=s*s
        for p0 in sp.primerange(5,n//2+1):
            p=int(p0); q=p
            while q*p<=n:q*=p
            if not 2*q<=n<3*q:continue
            o=int(sp.n_order(2,p)); r=o//2 if o%2==0 else o
            if r<=1 or r%2==0 or (o%2==0 and r%3==0):continue
            if (n-9)%r and (n+9)%r:continue
            if pow(3*(pow(2,n,p)+1)%p,(p-1)//2,p)==p-1:
                if n<=625: small.append((n,p,direct(n,p)))
    print('full resultants',small)
    n=441; pool=[]; actual=[]
    for p0 in sp.primerange(5,n//2+1):
        p=int(p0); q=p; e=1
        while q*p<=n: q*=p; e+=1
        if not 2*q<=n<3*q: continue
        o=int(sp.n_order(2,p)); r=o//2 if o%2==0 else o
        c=pow(3*(pow(2,n,p)+1)%p,(p-1)//2,p)
        if c==p-1: actual.append(p)
        if r>1 and r%2 and not (o%2==0 and r%3==0) and ((n-9)%r==0 or (n+9)%r==0):
            pool.append((p,e,o,c))
    assert pool==[(151,1,15,1)] and 13 in actual and hard(n)
    print('hard-quarter obstruction',n,pool,'other witness',13)
