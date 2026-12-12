#!/usr/bin/env python3
"""Exact three-site arithmetic; the witness interval uses no floating point."""
from hashlib import sha256
from math import gcd,isqrt,lcm
from flint import fmpz_mod_poly_ctx,nmod_poly

S8=138092796998468805865121295
S9=15532131605
C0=540587322658434874326661654235648841838114254189064819069195044840
M59=227985784010710
K=11119682142588319881194177366432206922787803033204093513829016402424939859052335
M=12324622458253392926197726684768986827201827841895543066467346675899363349023640
B131=16910428693272333051631086641652604545240
B211=4635324915321488523170910
SITES={59:(503,81701),131:(3826,68333),211:(2966,62247),179:(2,64222)}
D2=2**480626

def fixture():
    assert 11*C0==lcm(B131,B211,179*178)
    assert M==lcm(C0,M59,11) and K%2
    assert K%C0==S8%C0 and K%M59==S9%M59 and K%11==1
    lo=max([3*D2//2]+[m*p**e for p,(m,e) in SITES.items()])
    hi=min([7*D2//4]+[(m+1)*p**e for p,(m,e) in SITES.items()])
    s=isqrt(lo)+1
    s+=(K-s)%M
    n=s*s
    assert lo<n<hi and n.bit_length()==480627
    assert gcd(n,59*131*211*179)==1
    raw=n.to_bytes((n.bit_length()+7)//8,"big")
    assert sha256(raw).hexdigest()=="0507a2d5813c2d1fac920d8322ac8ef3745f6ceb133337235f960cb0e977088d"
    return n

def chi(a,p):
    z=pow(int(a)%p,(p-1)//2,p)
    assert z in (1,p-1)
    return 1 if z==1 else -1

def polypow_sum(k,X,F):
    if k==0:return X**0,X-X
    u,v=polypow_sum(k//2,X,F)
    s=(v*(1+u))%F
    w=u*u%F
    return (w*X%F,(s+w)%F) if k%2 else (w,s)

def critical(n,p,period,h):
    m,k=SITES[p]
    assert n//p**k==m
    b=m//p
    X=nmod_poly([0,1],p)
    A=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    Q=A*(X-1)*h
    assert X.pow_mod(period,Q//X)==1
    assert period%(p-1)==0
    e=1+(n-1)%period
    assert A.gcd(X.pow_mod(e,A)-1)==h and h(1)!=0
    w0,r=divmod(X.pow_mod(e,Q)-1,(X-1)*h)
    assert not r
    _,sumx=polypow_sum(e,X,A*h)
    w1,r=divmod(sumx,h)
    assert not r and w1==w0
    n0=n-1-h.degree()
    angular=pow(int(A.leading_coefficient()),(n0-w0.degree())%(p-1),p)*int(A.resultant(w0))%p
    if n0*A.degree()%2:
        angular=-angular%p
    cs=[pow(j//p,-1,p*p) if j%p==0 else p*pow(j,-1,p*p)
        for j in range(1,m+1)]
    return cs,k,angular

def split_contacts(n,p,B,roots,orders):
    X=nmod_poly([0,1],p)
    h=(X-roots[0])*(X-roots[1])
    cs,k,reg=critical(n,p,B,h)
    ds=[]
    m=p*p
    for x,q in zip(roots,orders):
        assert n%q==0 and pow(x,q,p)==1
        assert all(pow(x,q//j,p)!=1 for j in (3,5,7,13) if q%j==0)
        y=pow(x,p,m)
        assert pow(y,q,m)==1 and p%q==1 and pow(y,pow(p,k,q),m)==y
        d=0
        for c in reversed(cs):
            d=(d*y+c)%m
        d=d*y%m
        assert d%p==0 and d>0
        ds.append(d//p)
    sing=ds[0]*ds[1]%p
    unit=reg*sing%p
    gam=chi((1-roots[0])*(1-roots[1]),p)
    return tuple(ds),reg,sing,unit,chi(-sing,p),chi(-sing,p)*gam

def nonsplit_contact(n):
    p=59
    h=nmod_poly([17,20,1],p)
    cs,k,reg=critical(n,p,M59,h)
    C=fmpz_mod_poly_ctx(p*p);F=C([17,20,1]);X=C([0,1])
    z=X.pow_mod(p*pow(p,-1,145),F)
    assert z==C([1947,1122]) and z.pow_mod(145,F)==1 and n%145==0
    assert all(z.pow_mod(145//q,F)!=1 for q in (5,29))
    y=z.pow_mod(pow(p,k,145),F)
    A=C([0])
    for c in reversed(cs):A=(A*y+c)%F
    A=A*y%F
    ds=tuple(int(A[i])//p for i in range(2))
    assert A==C([p*x for x in ds]) and any(ds)
    a,b=ds
    sing=(a*a-20*a*b+17*b*b)%p
    V=nmod_poly(list(ds),p);X=nmod_poly([0,1],p)
    assert int(h.resultant(V))==sing
    def trace(T):
        return (2*int(T[0])-20*int(T[1]))%p
    def hus(T):
        det=trace(T)*trace(T*X*X%h)-trace(T*X%h)**2
        return chi(-det,p)
    assert chi(20**2-4*17,p)==-1
    return ds,reg,sing,reg*sing%p,hus(V),hus(V*(1-X)%h)

if __name__=="__main__":
    n=fixture()
    rows=[
        nonsplit_contact(n),
        split_contacts(n,131,B131,(58,9),(5,65)),
        split_contacts(n,211,B211,(188,36),(5,105))]
    assert rows==[
        ((5,12),40,34,3,-1,1),
        ((68,103),94,61,101,-1,-1),
        ((7,15),143,105,34,-1,-1)]
    for p,row in zip((59,131,211),rows):
        assert chi(row[3],p)==1
        print("prime",p,"degree two, depth-one digits",row[0],
              "regular/singular/full",row[1:4],"Hasse",row[4:])
    assert pow(pow(58,1,131),1,131)==pow(9,13,131)
    assert pow(188,3,211)==pow(36,21,211)
    assert chi(2,131)==chi(2,211)==-1
    u=rows[0][4]*rows[1][4]*rows[2][4]
    v=rows[0][5]*rows[1][5]*rows[2][5]
    assert (u,v)==(-1,1)
    unit=(pow(2,n%178,179)+1)*pow(3,-1,179)%179
    assert unit==159 and chi(unit,179)==-1
    print("exact degree bits",n.bit_length(),"three-site signs",u,v,"outside 179 unit",unit)
