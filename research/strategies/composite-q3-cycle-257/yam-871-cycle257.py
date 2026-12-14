from fractions import Fraction as F
from math import lcm
from functools import lru_cache
E=4795268737191936

def nmod(M):
    return 9*pow(257,2*E,M)%M

def bounds(x):
    t=F(x-1,x+1) if isinstance(x,int) else (x-1)/(x+1)
    h=sum(2*t**(2*j+1)/(2*j+1) for j in range(40))
    return h,h+2*t**81/(81*(1-t*t))

@lru_cache(None)
def log(x):
    k=x.bit_length()-1
    a,b=bounds(2)
    c,d=bounds(F(x,1<<k))
    return (k*a+c,k*b+d)

def add(a,b):
    return (a[0]+b[0],a[1]+b[1])

def times(k,a):
    return (k*a[0],k*a[1])

def check_window(p,k,t,lo,hi):
    # lo*p^(k-t) < n < hi*p^(k-t)
    n=add(log(9),times(2*E,log(257)))
    assert add(log(lo),times(k-t,log(p)))[1] < n[0]
    assert n[1] < add(log(hi),times(k-t,log(p)))[0]
    print(p,k,lo,hi)

def chi(x,p):
    return (pow(x,(p-1)//2,p)+1)%p-1

def det(mat,p):
    a=[row[:] for row in mat]
    d=len(mat)
    v=1
    for j in range(d):
        i=next((i for i in range(j,d) if a[i][j]%p),None)
        if i is None: return 0
        if i!=j:
            a[i],a[j]=a[j],a[i]
            v=-v
        v=v*a[j][j]%p
        for i in range(j+1,d):
            w=a[i][j]*pow(a[j][j],-1,p)%p
            a[i]=[(x-w*y)%p for x,y in zip(a[i],a[j])]
    return v

def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%p
    return c

def norm(h,w,p):
    # determinant of multiplication by w modulo monic polynomial h
    d=len(h)-1
    def red(poly):
        u=poly[:]+[0]*d
        for i in range(len(u)-1,d-1,-1):
            for j,x in enumerate(h):
                u[i-d+j]=(u[i-d+j]-u[i]*x)%p
        return u[:d]
    return det([red([0]*j+w) for j in range(d)],p)

def contact_unit(p,z,m):
    # Direct evaluation of all denominators surviving at precision p^4.
    Q=p**4
    w=pow(z,p**3,Q)
    assert pow(w,p,Q)==w and w%p==z
    c=0
    for j in range(4):
        B=p**(4-j)
        l=(m//p**(3-j))%(B*(p-1))
        # blocks of period B(p-1) sum to zero by the root's geometric sum
        a=1
        for i in range(1,l+1):
            a=a*w%B
            if i%p: c=(c+p**j*a*pow(i,-1,B))%Q
    v=0
    assert c
    while c%p==0: c//=p;v+=1
    return v,c%p

from flint import nmod_poly as Poly
from math import isqrt

# Critical values with first two leading digits bp+j. For stages >=2.
def depth_one(p,z,m):
    b,j=divmod(m,p)
    zz=pow(z,p,p**2)
    assert pow(zz,p,p**2)==zz
    top=sum(pow(zz,i,p**2)*pow(i,-1,p**2) for i in range(1,b+1))%(p**2)
    assert top%p==0
    # The jth prefix of nonzero residue classes, repeated with ratio z.
    a=v=0
    x=1
    for i in range(1,p):
        x=(x*z)%p
        a=(a+x*pow(i,-1,p))%p
        if i==j:v=a
    tail=((pow(z,b,p)-1)*pow(z-1,-1,p)*a+pow(z,b,p)*v)%p
    unit=(top//p+tail)%p
    assert unit
    return 1,unit

def verify_contacts(p,m,ds,zs,expect):
    for d,z in zip(ds,zs):
        assert nmod(d)==0
        assert pow(z,d,p)==1 and all(pow(z,k,p)!=1 for k in range(1,d))
    b=m//(p**3 if p==19 else p)
    X=Poly([0,1],p)
    r,s=zs
    F=Poly([0]+[b*pow(i,-1,p)%p for i in range(1,b+1)],p)
    h,rem=divmod(F,X*(X-r)*(X-s))
    assert not rem and h(1) and h(r) and h(s)
    # The other nonzero roots are covered by the factors of h.
    # Explicitly prove the period used on every factor: no irreducibility oracle needed.
    den=(X-1)*(X-r)*(X-s)
    product=Poly([1],p)
    factor_norm=1
    for f,a in h.factor()[1]:
        product*=f**a
        assert a==1
        period=p**f.degree()-1
        if f.degree()==1:
            assert pow(-int(f[0]),period,p)==1
            tail=Poly([pow(-int(f[0]),nmod(period),p)-1],p)
        else:
            assert X.pow_mod(period,f).is_one()
            tail=X.pow_mod(nmod(period),f)-1
        assert tail.gcd(f).is_one()
        T=(tail*den.xgcd(f)[1])%f
        assert (den*T-tail)%f==0
        factor_norm=factor_norm*int(f.resultant(T))%p
    assert product==h
    n=nmod(p*(p-1))
    T0=pow(r*s,-1,p)
    Tr=n*pow(r*(r-1)*(r-s),-1,p)%p
    Ts=n*pow(s*(s-1)*(s-r),-1,p)%p
    R=pow(b,3-n,p)*T0*Tr*Ts*factor_norm%p
    lift=contact_unit if p==19 else depth_one
    u,v=[lift(p,z,m) for z in zs]
    unit=R*u[1]*v[1]%p
    assert (u,v,R,unit)==expect
    assert chi(unit,p)==1
    print('p',p,'orders',ds,'depth/units',u,v,'regular/full unit',R,unit)
    return {ds[0]:p**u[0],ds[1]:p**v[0]}

def main():
    cells=[
        (2,76778242244891382,2,6,7),
        (3,48441677459218983,0,1,2),
        (7,27348961701151077,0,2,3),
        (19,18074282577070399,3,34745,34746),
        (1543,7249028018125290,1,234535,234536),
        (13879,5579564332532839,1,203520,203521),
        (23131,5295949668164607,1,48012828,48012829)]
    for cell in cells: check_window(*cell)
    for p in (3,7,19,257,1543,13879,23131):
        assert all(p%i for i in range(2,isqrt(p)+1))
    H=[0]+[2520//i for i in range(1,10)]
    assert sum(H)%257==190
    assert norm([1,1,1],H,257)==148
    assert norm([1,0,0,1,0,0,1],H,257)==45
    assert chi(148,257)==chi(45,257)==-1
    rows=[
        (19,34745,(3,9),(7,17),((3,17),(1,3),14,11)),
        (1543,234535,(3,771),(681,728),((1,488),(1,723),945,1068)),
        (13879,203520,(9,2313),(871,11949),((1,11595),(1,11598),1889,12315)),
        (23131,48012828,(771,2313),(9552,22106),((1,10911),(1,21866),3165,7981))]
    extracted={d:1 for d in [3,9,771,2313]}
    for row in rows:
        for d,m in verify_contacts(*row).items():
            extracted[d]*=m
    for d,t in extracted.items():
        assert t%8==5 and t%3==1
        assert chi(t,257)==(-1 if d in (3,9) else 1)
        print('order',d,'stripped integer',t,'mod8',t%8,'mod3',t%3,'257-sign',chi(t,257))
    assert nmod(6)==3 and 3*(1+pow(2,nmod(6),7))%7==6 and chi(6,7)==-1
    print('Band 2 at 7 detects a nonsquare. This example is NOT residual.')

if __name__=='__main__':main()
