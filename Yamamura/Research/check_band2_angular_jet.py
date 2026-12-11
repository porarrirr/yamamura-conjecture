"""Tame Band-2 isolated angular squareclasses: exact search and replay."""
from math import isqrt
from sympy import factorint, n_order, primerange, isprime
from flint import nmod_poly


def q_p(a, p):
    return (pow(a, p-1, p*p)-1)//p


def depth(n, p):
    e, power = 0, 1
    while power*p <= n:
        e, power = e+1, power*p
    assert 2*power <= n < 3*power
    return e, power


def first(n, p, prefix=None):
    e, power = depth(n, p)
    r = n//(power//p)-2*p
    if prefix is None:
        prefix = sum(pow(-2, j, p)*pow(j, -1, p) for j in range(1, r+1))
    return (int(e == 1)+3*q_p(3,p)+4*prefix) % p


def reduced(n,p,k):
    """Exact normalized value, skipping all terms invisible at precision k."""
    e,power = depth(n,p)
    m=p**k
    a=pow(-2,p**(k-1),m)
    j0=max(e-k+1,0)
    v=n//p**j0
    h=e-j0
    total=power % m
    x=1
    for j in range(1,v+1):
        x=x*a % m
        unit=j
        coef=p**h
        while unit%p == 0:
            unit//=p
            coef//=p
        total=(total+coef*x*pow(unit,-1,m))%m
    return total


def dense(n,p,k):
    """Independent full Horner evaluation using the Hensel root of X^n-1."""
    _,power=depth(n,p)
    m=p**k
    root=(-2)%p
    pk=p
    for _ in range(1,k):
        pk1=pk*p
        error=(pow(root,n,pk1)-1)//pk
        derivative=n*pow(root,n-1,p)%p
        root+=pk*((-error*pow(derivative,-1,p))%p)
        pk=pk1
    value=0
    for j in range(n,0,-1):
        unit=j
        coeff=power
        while unit%p==0:
            unit//=p
            coeff//=p
        value=(value+coeff*pow(unit,-1,m))*root % m
    return (value+power)%m


def third(n,p):
    """Third-precision evaluation with only O(p) field operations."""
    e,P=depth(n,p)
    a=pow(-2,p*p,p**3)
    value=P+a+a*a*pow(2,-1,p**3)
    if e>=1:
        p2=p*p
        value+=p*sum(pow(a,j,p2)*pow(j,-1,p2)
                     for j in range(1,n//p**(e-1)+1) if j%p)
    if e>=2:
        blocks,tail=divmod(n//p**(e-2),p)
        x=a%p
        weighted=[pow(x,j,p)*pow(j,-1,p)%p for j in range(1,p)]
        geometric=(1-pow(x,blocks,p))*pow(1-x,-1,p)%p
        value+=p*p*(geometric*sum(weighted)+pow(x,blocks,p)*sum(weighted[:tail]))
    return value%p**3


def class_from_value(n,p,k):
    r=third(n,p) if k==3 else reduced(n,p,k)
    if not r:
        return None
    v=0
    while r%p==0:
        r//=p
        v+=1
    return v, r%p, pow(6*r,(p-1)//2,p)


def q3(n):
    return 6*(1<<(n.bit_length()-1))<=4*n<7*(1<<(n.bit_length()-1))


def search(limit=750):
    out={}
    rows=0
    for p in primerange(5,limit):
        d=int(n_order(-2,p))
        if d%2==0:
            continue
        b=1
        for l,k in factorint(d).items():
            b*=int(l)**((int(k)+1)//2)
        low=[0]
        jpow=1
        for j in range(1,p):
            jpow=(-2*jpow)%p
            low.append((low[-1]+jpow*pow(j,-1,p))%p)
        for e in range(1,15):
            power=p**e
            left=(isqrt(2*power-1)+b)//b
            right=isqrt(3*power-1)//b
            width=max(0, (right-(left|1))//2+1)
            offsets=range(width) if width<=800 else sorted(set(range(200)) | {i*(width-1)//600 for i in range(601)})
            for offset in offsets:
                j=(left|1)+2*offset
                s=b*j
                n=s*s
                if not q3(n) or s%p==0:
                    continue
                rows+=1
                if first(n,p,low[n//(power//p)-2*p])!=0:
                    continue
                result=class_from_value(n,p,3)
                if not result:
                    continue
                val,unit,character=result
                key=(val,character==1,isprime(s))
                candidate=(n,s,p,e,d,result)
                if key not in out or candidate<out[key]:
                    out[key]=candidate
    print(rows)
    for key,ans in sorted(out.items()):
        print(key,ans)



def replay():
    from collections import Counter
    controls=0
    for p in primerange(5,70):
        for e in (1,2,3):
            P=p**e
            for r in range(p):
                n=2*P+r*(P//p)
                assert first(n,p)==reduced(n,p,2)//p
                if e<3 or p<=17:
                    assert third(n,p)==reduced(n,p,3)
                controls+=1
    print(f"{controls} first-digit identities across depths 1–3")

    p=11
    outcomes=Counter()
    frontier=[]
    for D in range(242,363):
        n=D*p
        v=third(n,p)
        assert v==reduced(n,p,3)
        if v==0:
            frontier.append(D)
        elif v%121:
            assert v%11==0
            outcomes["odd"]+=1
        else:
            outcomes["square" if pow(6*(v//121),5,11)==1 else "angular"]+=1
    assert outcomes=={"odd":88,"square":13,"angular":17}
    assert frontier==[264,266,273]
    assert max(Counter(sum(pow(-2,j,11)*pow(j,-1,11)
                           for j in range(1,r+1))%11 for r in range(11)).values())==3

    def children(k, parents):
        fresh=[]
        outcomes=Counter()
        for D in parents:
            vals=[reduced((D*11+r)*11,11,k) for r in range(11)]
            m=11**(k-1)
            assert all(v % m == 0 for v in vals)
            for r,v in enumerate(vals):
                if not v:
                    fresh.append(D*11+r)
                else:
                    outcomes[pow(6*(v//m),5,11)]+=1
        return fresh,outcomes
    frontier,stats=children(4,frontier)
    assert frontier==[2909,2931] and stats=={1:23,10:8}
    frontier,stats=children(5,frontier)
    assert frontier==[32242,32248] and stats=={1:12,10:8}
    print("121 third-, 33 fourth-, and 22 fifth-precision cells replayed")

    for s,p,v,unit,character in ((83,2657,1,224,2656),
                                  (165,10891,1,9424,1),
                                  (675,11,2,5,10),
                                  (1895,11,2,7,1)):
        n=s*s
        assert q3(n) and s%p and pow(-2,n,p)==1
        assert third(n,p)==dense(n,p,3)
        assert class_from_value(n,p,3)==(v,unit,character)
        if n<=28_000:
            _,power=depth(n,p)
            g=nmod_poly([0]*power+[1]+[0]*(power-1)+[pow(2,-1,p)],p)
            H=nmod_poly([1]*n,p)
            Q,R=divmod(H,nmod_poly([2,1],p))
            assert not R
            assert Q.resultant(g)%p==n*pow(6,-1,p)*pow(2,1-n,p)%p
        print(f"s={s}, p={p}: v={v}, normalized unit={unit}, full character={character}")

    for s,n0,a in ((675,6672439225,2),(1895,434931025,1)):
        n=(s*11**a+10)**2
        assert n==n0 and q3(n) and pow(-2,n,11)==1
        assert class_from_value(n,11,3)==class_from_value(s*s,11,3)
    print("PASS: four independent dense Hensel/Horner controls, two complementary FLINT resultants, two transported Q3 anchors")


if __name__ == "__main__":
    import sys
    search() if "--search" in sys.argv else replay()
