"""Complementary squareclasses and paired split Band-3 jet controls."""
from collections import Counter
from math import isqrt
from sympy import isprime, primerange, sqrt_mod
from flint import nmod_poly


def q3(n):
    K=n.bit_length()-1
    return 6*2**K<=4*n<7*2**K


def roots(p):
    z=sqrt_mod(-39,p,all_roots=True)
    return sorted({(int(t)-3)*pow(4,-1,p)%p for t in z})


def depth(n,p):
    e,P=1,p
    while P*p<=n:
        e,P=e+1,P*p
    assert 3*P<=n<4*P
    return e,P


def S(n,p,x):
    return n%p if x==1 else (pow(x,n,p)-1)*pow(x-1,-1,p)%p


def active(n,p):
    return [x for x in roots(p) if x!=1 and pow(x,n,p)==1]


def complement(n,p):
    aa=active(n,p)
    assert aa and n%p and isqrt(n)**2==n and n%2
    if len(aa)==2:
        return 8*n*n*pow(3861,-1,p)*pow(3,3-n,p)%p
    a=aa[0]
    derivative=n*pow(a*(a-1),-1,p)%p
    val=pow(3,2-n,p)*pow(a,-1,p)%p
    if p==13:
        return val*derivative**2%p
    z=next(x for x in roots(p) if x!=a)
    return val*derivative*S(n,p,z)*pow(z-a,-1,p)%p


def stable(D,p,k,a):
    mod=p**k
    z=pow(a,p**(k-1),mod)
    total=0
    for t in range(k):
        M=p**(k-t)
        total+=p**t*sum(pow(z,j,M)*pow(j,-1,M)
                        for j in range(1,D//p**(k-1-t)+1) if j%p)
    return total%mod


def actual(n,p,k,a,dense=False):
    e,P=depth(n,p)
    m=p**k
    z=a
    pk=p
    for _ in range(1,k):
        h=(pow(z,n,pk*p)-1)//pk
        z+=pk*(-h*pow(n*pow(z,n-1,p),-1,p)%p)
        pk*=p
    assert pow(z,n,m)==1
    jump=1 if dense else p**max(e-k+1,0)
    x=1
    step=pow(z,jump,m)
    g=P
    for j in range(jump,n+1,jump):
        x=x*step%m
        c=P
        h=j
        while h%p==0:
            h//=p
            c//=p
        g=(g+c*x*pow(h,-1,m))%m
    return g%m


def val_unit(g,p):
    if not g:
        return None
    v=0
    while g%p==0:
        g//=p
        v+=1
    return v,g%p


def classify(C,vals,p):
    if any(v is None for v in vals):
        return '?'
    v=sum(t[0] for t in vals)
    for _,w in vals:
        C=C*w%p
    if v%2:
        return 'odd'
    return 'square' if pow(C,(p-1)//2,p)==1 else 'angular'


def prefix(a,p):
    out=[0]
    for j in range(1,p):
        out.append((out[-1]+pow(a,j,p)*pow(j,-1,p))%p)
    return out


def table(p,aa,comp,cap=4):
    now=[3]
    stats=[]
    prefs=[prefix(a,p) for a in aa]
    for k in range(2,cap+1):
        counts=Counter()
        deeper=[]
        m=p**k
        for T in now:
            bases=[stable(T*p,p,k,a) for a in aa]
            cs=[p**(k-1)*pow(a,T*p,p) for a in aa]
            for r in range(p):
                v=[val_unit((b+c*pref[r])%m,p) for b,c,pref in zip(bases,cs,prefs)]
                x=classify(comp,v,p)
                counts[x]+=1
                if x=='?':
                    deeper.append(T*p+r)
        stats.append((k,counts,deeper))
        now=deeper
        if not now:
            break
    return stats


def search(limit=20000):
    total=Counter()
    hits=[]
    for q in primerange(5,limit+1):
        n=q*q
        if not q3(n):
            continue
        total['roots']+=1
        lo=n//4+1
        hi=n//3
        for k in range((lo-1+2*q-1)//(2*q),(hi-1)//(2*q)+1):
            p=2*k*q+1
            if p<=q or not isprime(p):
                continue
            total['primes']+=1
            aa=active(n,p)
            if aa:
                hits.append((q,p,aa))
                total[len(aa)]+=1
    return total,hits


def anchors(p,period,aa,comp,classes):
    out={}
    for e in range(2,8):
        P=p**e
        low=((isqrt(3*P-1)+period)//period)|1
        for j in range(low,isqrt(4*P-1)//period+1,2):
            s=period*j;n=s*s
            if s%p==0 or not q3(n):
                continue
            r=n//(P//p)-3*p
            first=[stable(3*p+r,p,2,a) for a in aa]
            vals=[val_unit(v,p) for v in first]
            if any(v is None for v in vals):
                D=n//(P//p**2) if e>=3 else n
                vals=[val_unit(stable(D,p,3,a),p) for a in aa]
            label=classify(comp,vals,p)
            if label in classes and label not in out:
                out[label]=(s,e,r,first,vals)
                if len(out)==len(classes):
                    return out
    return out



def dense_comp(n,p):
    _,P=depth(n,p)
    U=nmod_poly([1],p)
    for a in active(n,p):
        U*=nmod_poly([-a,1],p)
    C,rest=divmod(nmod_poly([1]*n,p),U)
    assert not rest
    coeff=[0]*(3*P+1)
    for j in range(1,4):
        coeff[j*P]=pow(j,-1,p)
    assert C.resultant(nmod_poly(coeff,p))==complement(n,p)


def replay():
    import subprocess
    import sys
    assert table(71,[5,29],858,cap=3)==[
        (2,Counter(angular=38,square=32,**{'?':1}),[251]),
        (3,Counter(odd=70,**{'?':1}),[17885])]
    assert table(13,[9],1,cap=3)==[
        (2,Counter(odd=12,**{'?':1}),[44]),
        (3,Counter(angular=6,square=4,**{'?':3}),[572,575,579])]
    aa=[5,29]
    assert sum(all(pow(stable(213+r,71,2,a)//71,35,71)==70 for a in aa)
               for r in range(71))==13
    for p,s,expected in ((71,10045,'angular'),(71,81305,'square'),(71,673015,'odd'),
                         (13,315,'odd'),(13,14589,'square'),(13,14655,'angular')):
        n=s*s
        _,P=depth(n,p)
        aa=active(n,p)
        assert q3(n) and n%p and len(aa)==(2 if p==71 else 1)
        D=n//(P//p**2)
        vals=[val_unit(actual(n,p,3,a),p) for a in aa]
        assert vals==[val_unit(stable(D,p,3,a),p) for a in aa]
        assert classify(complement(n,p),vals,p)==expected
        if s==81305:
            assert [w for v,w in vals]==[53,21]
            assert all(pow(w,35,71)==70 for v,w in vals)
        print(f"p={p}, s={s}: {vals} -> {expected}")
    for n,p in ((65**2,11),(315**2,13),(1085**2,71)):
        dense_comp(n,p)
        for a in active(n,p):
            assert actual(n,p,2,a,True)==actual(n,p,2,a)

    stats,rows=search()
    assert stats=={'roots':445,'primes':17745,1:8}
    assert [(q,p,x[0]) for q,p,x in rows]==[
        (1847,923501,900010),(2677,1938149,439620),(2689,1855411,911559),
        (3623,3528803,1928284),(14221,58163891,30407853),(14431,59109377,41483477),
        (14437,62194597,19680338),(15137,70508147,33279548)]
    expected=[192440,1554119,1025147,943585,15007092,14845993,1282258,2493682]
    for (q,p,aa),v in zip(rows[:2],expected):
        assert actual(q*q,p,2,aa[0],True)==p*v
    if len(sys.argv)>1:
        data=''.join(f"{q} {p} {x[0]}\n" for q,p,x in rows)
        ans=subprocess.check_output([sys.argv[1],"--verify"],input=data,text=True)
        assert [int(line.split()[-1]) for line in ans.splitlines()]==expected
    assert all(v%p for (_,p,_),v in zip(rows,expected))
    print(f"PASS: {stats}; " + ("all eight jet values verified by C++" if len(sys.argv)>1
                               else "two dense jet values verified; pass the C++ binary to verify all eight"))


if __name__=='__main__':
    replay()
