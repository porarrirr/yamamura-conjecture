"""Exact global odd-valuation evidence at 237², prior to large lifted-fibre tests."""
from argparse import ArgumentParser
from array import array
from math import lcm, prod
from subprocess import Popen, PIPE, check_output
from time import monotonic
from flint import fmpz, fmpz_poly, nmod_poly
from sympy import isprime, primerange

N=237**2
ORDERS=(3,9,79,237,711,6241,18723,56169)
LOW={
    19:[(5,9,6)],61:[(13,3,46)],73:[(2,9,47)],
    1423:[(1054,79,243),(1205,711,905)],3319:[(320,237,1297)]}
HIGH={
    129403:(51852,711,101097),
    238897:(218336,711,219382),
    1064269:(222958,9,109456),
    170184871:(130856998,9,7539589),
    1324158817:(216181932,79,408145211)}
PROBES=(5,7,11,13,17,23,31,41)
MASKS=(53,38,8,18,167,162,21,226)


def normalized_band(p):
    P=1
    while P*p<=N:
        P*=p
    return P,N//P


def critical_factor(p, b, exponent):
    H=nmod_poly([pow(i,-1,p) for i in range(1,b+1)],p)
    X=nmod_poly([0,1],p)
    return H.gcd(X.pow_mod(exponent,H)-1)


def depth_one(p,P,x):
    m=p*p
    w=pow(x,p,m)
    assert pow(w,N,m)==1
    base=max(1,P//p)
    W=pow(w,base,m)
    scale=P//base
    v=0
    for j in range(N//base,0,-1):
        c=pow(j//p,-1,m) if j%p==0 else scale*pow(j,-1,m)
        v=(v*W+c)%m
    u=(P+v*W)%m
    assert u%p==0 and u
    return u//p,w


def order(x,p):
    return next(d for d in ORDERS if pow(x,d,p)==1)


def check_low():
    hits={}
    checked=0
    for p in primerange(3,N+1):
        if N%p==0:
            continue
        P,b=normalized_band(p)
        if b==1:continue
        checked+=1
        D=critical_factor(p,b,N)
        X=nmod_poly([0,1],p)
        if D(1)==0:D//=X-1
        if D.degree()==0:continue
        data=[]
        for f,e in D.factor()[1]:
            assert e==1 and f.degree()==1
            x=-int(f[0])%p
            u,_=depth_one(p,P,x)
            data.append((x,order(x,p),u))
        hits[p]=sorted(data)
    assert hits==LOW
    print("complete tame",checked,"nontrivial band checks; depth-one table",hits,flush=True)
    for p,e in ((3,2),(79,2)):
        P,b=normalized_band(p)
        f=critical_factor(p,b,N//(p**e))
        if p==3:
            assert f==nmod_poly([-1,1],p)
        else:
            assert f.degree()==0


def check_high():
    for p,(x,d,u) in HIGH.items():
        assert p>N and isprime(p)
        F=nmod_poly([1]+[pow(i,-1,p) for i in range(1,N+1)],p)
        X=nmod_poly([0,1],p)
        assert F.gcd(nmod_poly([1]*N,p))==X-x
        actual,w=depth_one(p,1,x)
        assert order(x,p)==d and actual==u
        if p==1064269:
            assert p%3==1 and p%79==60 and pow(p,39,79)==78
            assert w==224038425879
        if p==170184871:
            assert p%3==1 and p%79==69 and pow(p,39,79)==78
            assert w==3935727792728488
        print("full private witness",p,d,x,u,flush=True)


def low_norms():
    L=fmpz(lcm(*range(1,N+1)))
    a=[L]+[L//i for i in range(1,N+1)]
    ans=[]
    for d in (3,9):
        f=fmpz_poly([sum(a[i::d]) for i in range(d)])
        w=fmpz_poly.cyclotomic(d).resultant(f)
        ans.append(w)
    assert [w.bit_length() for w in ans]==[162022,486066]
    assert [int(w%79) for w in ans]==[16,20]
    def val(w,p):
        k=0
        while w%p==0:w//=p;k+=1
        return k
    assert [val(w,3) for w in ans]==[2,6]
    assert ans[0].gcd(ans[1])==9
    U=ans[0]//61
    V=ans[1]//(19*73*1064269)
    assert (int(U%79),int(V%79))==(43,3)
    assert pow(int(U%79),39,79)==pow(int(V%79),39,79)==78
    p=1064269
    assert [val(w,p) for w in ans]==[0,1]
    assert int(ans[1]%(p*p))==401687048670
    p=170184871
    assert [val(w,p) for w in ans]==[0,1]
    assert int(ans[1]%(p*p))==26680972090583884
    assert int((V//p)%79)==55 and pow(55,39,79)==1
    print("exact low norms: 3-depths 2,6; new prime depths 0,1; gcd 9; both residual characters negative",flush=True)
    return ans


def removed_by_packet():
    out={d:[] for d in ORDERS}
    for p,contacts in LOW.items():
        for x,d,u in contacts:out[d].append(p)
    for p,(x,d,u) in HIGH.items():out[d].append(p)
    return out


def character_matrix():
    packets=removed_by_packet()
    basis={}
    masks=[]
    for p in PROBES:
        P,b=normalized_band(p)
        H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
        values=[]
        for d in ORDERS:
            phi=nmod_poly([int(c%p) for c in fmpz_poly.cyclotomic(d)],p)
            v=int(phi.resultant(H))*pow(prod(packets[d]),-1,p)%p
            assert v
            values.append(v)
        mask=sum(int(pow(v,(p-1)//2,p)!=1)<<i for i,v in enumerate(values))
        masks.append(mask)
        residual=mask
        while residual and residual.bit_length() in basis:
            residual^=basis[residual.bit_length()]
        assert residual
        basis[residual.bit_length()]=residual
        print("probe",p,values,"parity mask",mask,"pivot",residual,flush=True)
    assert tuple(masks)==MASKS and len(basis)==8
    assert [p for p,v in zip(PROBES,masks) if v.bit_count()%2]==[7,11,17,23,31]


def sector_discovery(binary,ans,bound):
    # Independent small progression and segment-boundary controls.
    for test in (1009,20003,(1<<20)+17):
        ground=[p for p in primerange(3,test+1) if p%3==1 and pow(p,39,79)==78]
        z=array("I")
        z.frombytes(check_output([binary,str(test)]))
        assert list(z)==ground
    # Optional exact replay of the search that found the two new primes.
    B=ans[0]*ans[1]//(19*61*73)
    assert int(B%79)==77 and pow(int(B%79),39,79)==78
    start=monotonic()
    found=[]; count=0
    with Popen([binary,str(bound)],stdout=PIPE) as pipe:
        while True:
            data=pipe.stdout.read(4*4096)
            if not data:break
            primes=array("I")
            assert primes.itemsize==4
            primes.frombytes(data)
            count+=len(primes)
            D=B.gcd(fmpz(prod(primes)))
            for p in primes if D>1 else ():
                if D%p:continue
                k=0
                while B%p==0:B//=p;k+=1
                found.append((p,k))
        assert pipe.wait()==0
    if bound==10**8:
        assert count==1440582 and found==[(1064269,1)]
        assert pow(int(B%79),39,79)==1
    else:
        assert bound==10**9 and count==12711947
        assert found==[(1064269,1),(170184871,1)]
        assert pow(int(B%79),39,79)==78
    print("sector sieve",count,found,f"{monotonic()-start:.2f}s",flush=True)


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--sector-sieve")
    p.add_argument("--sector-bound",type=int,choices=(10**8,10**9),default=10**9)
    a=p.parse_args()
    check_low()
    check_high()
    ans=low_norms()
    character_matrix()
    if a.sector_sieve:sector_discovery(a.sector_sieve,ans,a.sector_bound)
