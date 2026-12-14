from fractions import Fraction as F
from math import lcm
from functools import lru_cache
E=41238027097

def nmod(M):
    return 9*pow(29,2*E,M)%M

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
    n=add(log(9),times(2*E,log(29)))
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

def verify_pair(p,m,r,s,c,d,ab,h):
    # H_b = leading*X(X-r)(X-s)*h(X)
    b=m//p**3
    fac=mul(mul([0,1],[-r,1],p),[-s,1],p)
    assert mul(fac,h,p)==[0]+[b*pow(k,-1,p)%p for k in range(1,b+1)]
    for z,o in [(r,c),(s,d)]:
        assert pow(z,o,p)==1
        assert all(pow(z,i,p)!=1 for i in range(1,o))
        assert nmod(o)==0
    a=contact_unit(p,r,m);u=contact_unit(p,s,m)
    assert (a,u)==ab
    n=nmod(p*(p-1))
    # T=G_n/((X-r)(X-s)); regular product up to its exact leading scalar.
    T0=pow(r*s,-1,p)
    Tr=n*pow(r*(r-1)*(r-s),-1,p)%p
    Ts=n*pow(s*(s-1)*(s-r),-1,p)%p
    if p==19:
        assert chi(60,p)==-1
        x,y=2,8
        traces=[x,y]
        for i in range(2,21):
            x,y=y,(8*y-x)%p
            traces.append(y)
        assert traces[10]==p-2 and traces[4]!=2
        # roots have norm 1 and order 20, hence are not n-th roots
        H=lambda x:(x*x-8*x+1)%p
        Th=(2-traces[nmod(20)])*pow(H(1)*H(r)*H(s),-1,p)%p
    else:
        t=47
        assert pow(t,261,p)==p-1 and nmod(522)==261
        Th=(pow(t,n,p)-1)*pow((t-1)*(t-r)*(t-s),-1,p)%p
    regular=pow(pow(b,-1,p),n-3,p)*T0*Tr*Ts*Th%p
    unit=regular*a[1]*u[1]%p
    assert chi(regular,p)==-1 and chi(unit,p)==1
    print('contacts',p,a,u,'regular',regular,'unit',unit)

def witness13():
    p=13
    h=[11*pow(j,-1,p)%p for j in range(1,12)]
    F=[7,7,3,11,1]
    G=[9,2,12,11,5,7,1]
    assert mul(F,G,p)==h
    # h divides X^T-1; h(1) nonzero. Work directly in F_13[X]/h.
    T=lcm(p**4-1,p**6-1)
    def timesX(a):
        c=[0]+a
        w=c.pop()
        return [(x-w*y)%p for x,y in zip(c,h)]
    def product(a,b):
        c=mul(a,b,p)
        for i in range(len(c)-1,9,-1):
            for j,y in enumerate(h):
                c[i-10+j]=(c[i-10+j]-c[i]*y)%p
        return c[:10]
    one=[1]+[0]*9
    def power(k):
        r=one;x=timesX(one)
        while k:
            if k%2: r=product(r,x)
            x=product(x,x)
            k//=2
        return r
    assert sum(h)%p and power(T)==one
    y=power(nmod(T))
    y[0]-=1
    R=norm(h,y,p)*pow(norm(h,[-1,1],p),-1,p)%p
    full=R*pow(11,1-nmod(12),p)%p
    assert R==5 and full==2 and chi(full,p)==-1
    print('13: monic',R,'full',full,'period',T,'exponent',nmod(T))

if __name__=='__main__':
    for cell in [(2,400667103830,2,6,7),(3,252792797084,0,1,2),
                 (53,69949837294,0,2,3),(13,108275538678,0,11,12),(19,94320607534,3,34743,34744),
                 (523,44367387014,3,682616086,682616087)]:
        check_window(*cell)
    for p in (3,13,19,29,53,523):
        assert all(p%i for i in range(2,p))
    H=[0]+[2520//i for i in range(1,10)]
    assert sum(H)==7129 and sum(H)%29==24
    assert norm([1,1,1],H,29)==8
    assert norm([1,0,0,1,0,0,1],H,29)==19
    assert [chi(x,29) for x in (8,19,523)]==[-1,-1,1]
    assert [chi(x,3) for x in (19,523)]==[1,1]
    assert (19%8,523%8)==(3,3)
    verify_pair(19,34743,7,17,3,9,((3,4),(1,3)),[1,-8,1])
    verify_pair(523,682616086,24,102,87,261,((3,197),(1,42)),[-47,1])
    witness13()
    assert nmod(52)==29 and 3*(pow(2,29,53)+1)%53==32 and chi(32,53)==-1
    print("Band 2 at 53: seed is not residual")
