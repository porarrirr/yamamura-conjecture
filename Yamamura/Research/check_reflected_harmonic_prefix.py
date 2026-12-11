"""Exact controls for the reflected clipped-harmonic rank theorem."""
from math import isqrt, prod
import argparse
import platform
import resource
import time

import flint
from flint import fmpz_poly, nmod_mat, nmod_poly


def prime(p):
    return p >= 2 and all(p % j for j in range(2,isqrt(p)+1))


def sieve(N):
    out=bytearray([1])*(N+1)
    out[:2]=bytes(2)
    for i in range(2,isqrt(N)+1):
        if out[i]:
            out[i*i::i]=bytes((N-i*i)//i+1)
    return out


def candidates(limit):
    table=sieve(limit**2)
    for t in range(3,limit+1):
        for q in range((t+1)//2,t-4):
            g=t-q
            if g+1>q:
                continue
            K=t*q
            for c in range(g+2,2*g-2):
                p=K+c
                if table[p]:
                    yield t,q,c,p


def moment_scan(limit):
    count=zero0=groups=0
    reflections=0
    for t,q,c,p in candidates(limit):
        groups+=1
        g=t-q
        K=t*q
        rmax=min(c-1,q)
        D=[prod(range(i,i+K,t))%p for i in range(1,rmax+1)]
        # Multiply the prefix weights by (t-1)! to make the binomial factors
        # update cheaply. All denominators evaluated are strictly below p.
        w=[]
        choose=1
        A=0
        for i in range(1,rmax+1):
            wi=(-1)**(t-i)*choose*D[i-1]*pow(K+i,-1,p)%p
            w.append(wi)
            choose=choose*(t-i)//i
            A=(A+wi)%p
            if i<=g:
                continue
            r=i
            count+=1
            assert c<=2*g-3 and c-r>=1 and r-(c-r)>=2*(r-g-1)+5
            if not A:
                zero0+=1
                assert any(sum(u*pow(j,a,p) for j,u in enumerate(w,1))%p
                           for a in range(1,g)),(t,q,r,p)
            if t<=31:
                # Independent reciprocal congruence of the actual D and
                # check that reflection applies to the whole matched tail.
                for j in range(c-r,r+1):
                    k=c-j
                    assert D[k-1]*j%p == (-1)**q*D[j-1]*(K+j)%p
                    Dj=prod(z-j for z in range(r+1,t+1))%p
                    Dk=prod(z-k for z in range(r+1,t+1))%p
                    Fj=D[j-1]*pow((K+j)*Dj,-1,p)%p
                    Fk=D[k-1]*pow((K+k)*Dk,-1,p)%p
                    assert Fk*j*j*Dk%p == (-1)**(q+1)*Fj*k*k*Dj%p
                    reflections+=1
    print('moment scan',groups,'prime windows,',count,'shapes,',zero0,
          'required higher moments,',reflections,'direct reflection checks',flush=True)


def extra_scan(limit):
    table=sieve(limit**2)
    groups=count=zero0=ordinary_defects=0
    for t in range(3,limit+1):
        for q in range((t+1)//2,t-4):
            g=t-q
            K=t*q
            for c in (2*g-2,2*g-1):
                rmax=min(c-1,q)
                p=K+c
                if rmax<=g or not table[p]:
                    continue
                groups+=1
                D=[prod(range(i,i+K,t))%p for i in range(1,rmax+1)]
                w=[]
                choose=1
                A=0
                for i in range(1,rmax+1):
                    wi=(-1)**(t-i)*choose*D[i-1]*pow(K+i,-1,p)%p
                    w.append(wi)
                    choose=choose*(t-i)//i
                    A=(A+wi)%p
                    if i<=g:
                        continue
                    count+=1
                    if A:
                        continue
                    zero0+=1
                    if not any(sum(u*pow(j,a,p) for j,u in enumerate(w,1))%p
                               for a in range(1,g)):
                        ordinary_defects+=1
                        assert sum(u*pow(j,g,p) for j,u in enumerate(w,1))%p
    print('two extra layers',groups,'prime windows,',count,'shapes,',
          zero0,'required higher moments,',ordinary_defects,'ordinary rank defects',flush=True)


def telescopes():
    X=fmpz_poly([0,1])
    count=0
    for t,q,c,p in candidates(49):
        g=t-q
        u=c-1
        for r in range(g+1,min(c-1,q)+1):
            a=c-r
            P=X**3
            for j in range(u-t+1,0):
                P*=X-j
            for j in range(1,a):
                P*=X-j
            assert P.degree()==t-r+2 and P.gcd(P(c-X)).degree()==0
            assert P(X+1)*X**2*(X-a+1)==P*(X+1)**2*(X+t-u)
            count+=1
    print('exact integer telescoping identities',count,flush=True)


ANCHORS=[
    (127,76,68,9721,63,6,92,90566161623093),
    (127,76,56,9721,63,6,92,90510239319647),
    (127,112,16,14243,3,5,82,2889074096491),
    (127,112,16,14249,21,5,82,2892117682987),
    (127,102,26,13001,21,3,54,168889553),
    (131,124,8,16253,65,16,237,620757091604856573073141866480488945),
]


def anchors():
    for t,q,r,p,f,e,K,s in ANCHORS:
        b=t*q+r
        n=s*s
        assert prime(t) and prime(p) and p>b and p<=t*q+2*(t-q)-3
        assert 2*q-t>23 and s%(2*t)==t and s%(t*t)!=0
        assert 6*2**K<=4*n<7*2**K and b*p**e<=n<(b+1)*p**e
        assert f%2 and pow(p,f,t)==1 and all(pow(p,j,t)!=1 for j in range(1,f))
        assert pow(p,f,t*t)!=1 and pow(p,f*t,t*t)==1
        A=nmod_mat([[pow(i+t*j,-1,p) if i+t*j<=b else 0 for j in range(q+1)]
                    for i in range(1,t+1)],p)
        assert A.rank()==q+1
        H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
        phi=nmod_poly([int(j%t==0) for j in range(t*(t-1)+1)],p)
        assert H.gcd(phi).degree()==0
        print('actual strict-Q3',s,'relative length',t,'base degree',f,
              'p',p,'b',b,'gap',p-b,flush=True)


def torsion_anchor():
    t,q,r,p,e,K,s=243,153,91,37357,3,60,1393919523
    b=t*q+r
    n=s*s
    assert prime(p) and p-t*q==2*(t-q)-2 and q%3==0
    assert p%3==1 and p%9!=1 and pow(p,t,3*t)==1 and pow(p,t//3,3*t)!=1
    assert 6*2**K<=4*n<7*2**K and b*p**e<=n<(b+1)*p**e and s%54==27
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    phi=nmod_poly([int(j%t==0) for j in range(2*t+1)],p)
    assert H.gcd(phi).degree()==0
    print('extra-layer actual primitive-729 anchor',s,p,b,p-b,flush=True)


def main():
    a=argparse.ArgumentParser()
    a.add_argument('--limit',type=int,default=250)
    limit=a.parse_args().limit
    start=time.monotonic()
    moment_scan(limit)
    extra_scan(limit)
    telescopes()
    anchors()
    torsion_anchor()
    print('PASS',platform.python_version(),flint.__version__,
          f'{time.monotonic()-start:.2f}s',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'KiB')


if __name__=='__main__':
    main()
