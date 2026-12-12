"""Independent two-packet companion at 237², including Cauchy caps."""
from math import lcm
from flint import fmpz, fmpz_poly, nmod_poly
from sympy import Poly, Symbol, cyclotomic_poly, divisors, isprime, primerange, primitive_root
from check_full_mixed_sylow_projection import fold,rot


def project(w):
    f=fold(w,39,78)
    f^=rot(f,26,39)  # order three
    return f^rot(f,6,39)  # order thirteen


def anchored_sec():
    q,n=79,237**2
    d=q*q
    r=int(primitive_root(q))
    saved=[]
    data=[(1423,1054,243,49,0x3933e13145),
          (1324158817,216181932,408145211,33,0xad7e21da5)]
    for p,root,digit,label,word in data:
        assert isprime(p) and p%q==1 and p%d!=1
        scale=p if p<n else 1
        if scale>1:
            assert p*p>n
            poly=[0]+[pow(j,-1,p) for j in range(1,n//p+1)]
        else:
            poly=[1]+[pow(j,-1,p) for j in range(1,n+1)]
        coeff=[0]*d
        for i,x in enumerate(poly):coeff[i%d]=(coeff[i%d]+x)%p
        A=nmod_poly([sum(coeff[i::q])%p for i in range(q)],p)
        parts=[nmod_poly(coeff[i::q],p) for i in range(q)]
        X=nmod_poly([0,1],p)
        z=pow(int(primitive_root(p)),(p-1)//q,p)
        es=[];us=[]
        for j in range(q-1):
            x=pow(z,pow(r,j,q),p)
            if int(A(x))==0:
                assert x==root
                es.append(j)
            fibre=nmod_poly([int(P(x)) for P in parts],p)
            v=(X**q-x).resultant(fibre)
            if j in (0,1,q-2):
                unfolded=nmod_poly(poly,p)
                assert v==(X**q-x).resultant(unfolded)
            assert v
            us.append(int(pow(int(v),(p-1)//2,p)!=1))
        assert es==[label]
        w=pow(root,p,p*p)
        assert pow(w,q,p*p)==1
        zz=1;u=scale
        for i in range(1,n+1):
            zz=zz*w%(p*p)
            R=pow(i//p,-1,p*p) if i%p==0 else scale*pow(i,-1,p*p)
            u=(u+zz*R)%(p*p)
        assert u==p*digit
        bit=sum((sum(us[(j+k)%(q-1)] for j in es)%2)<<k for k in range(q-1))
        s=project(bit)
        assert s==word
        saved.append(s)
        print(p,"label",label,"digit",digit,"mixed word",hex(s),flush=True)
    assert (saved[0]^saved[1])==0x33e4032ce0
    return saved[0]^saved[1]


def low_pair():
    q,n=79,237**2
    d=q*q
    hits=[]
    checks=0
    for p in primerange(3,n+1):
        if p%q!=1:
            continue
        P=p
        while P*p<=n:P*=p
        b=n//P
        if b<=1:
            continue
        checks+=1
        X=nmod_poly([0,1],p)
        H=nmod_poly([pow(i,-1,p) for i in range(1,b+1)],p)
        A=H.gcd(X.pow_mod(d,H)-1)
        if A(1)==0:A//=X-1
        if A.degree():hits.append((p,A))
    X=nmod_poly([0,1],1423)
    assert hits==[(1423,X-1054)]
    print("237² exact below-degree pair tests",checks,flush=True)


def low_growth_cap():
    """Complete tame low order-jump screen, independent of lower support."""
    q,n=79,237**2
    orders=divisors(q-1)
    checks=[]
    for p in primerange(3,n+1):
        if n%p==0:
            continue
        f=next(f for f in orders if pow(p,f,q)==1)
        if pow(p,f,q*q)==1:
            continue
        P=p
        while P*p<=n:P*=p
        b=n//P
        if b-1<q*f:
            continue
        X=nmod_poly([0,1],p)
        H=nmod_poly([pow(i,-1,p) for i in range(1,b+1)],p)
        A=H.gcd(X.pow_mod(n,H)-1)
        if A.degree()>0:
            assert (A//A.gcd(X.pow_mod(n//q,A)-1)).degree()==0
        checks.append((p,f,b))
    assert checks==[(317,1,177)]
    print("complete tame low growth screen:",checks,flush=True)


def cauchy_cap():
    q,n=79,237**2
    X=Symbol("x")
    sizes={1:[80627,396743],3:[161254,793485],9:[483761,2380454]}
    for t,expected in sizes.items():
        Phi=fmpz_poly([int(v) for v in Poly(cyclotomic_poly(q*t,X)).all_coeffs()[::-1]])
        results=[]
        for r in (0,1):
            js=[j for j in range(0,n//q+1) if 0<r+q*j<=n]
            den=fmpz(lcm(*(r+q*j for j in js)))
            c=[fmpz(0)]*(q*t)
            if r==0:c[0]=den
            for j in js:
                c[(t*j+q*(r+q*j))%(q*t)]+=den//(r+q*j)
            F=fmpz_poly(c)%Phi
            R=abs(Phi.resultant(F))
            # Independent modular evaluation of the literal rows.
            for p in (56171,100003,100019):
                assert isprime(p) and p>n
                v=[0]*(q*t)
                if r==0:v[0]=1
                for j in js:
                    slot=(t*j+q*(r+q*j))%(q*t)
                    v[slot]=(v[slot]+pow(r+q*j,-1,p))%p
                f=nmod_poly([int(z%p) for z in Phi],p)
                tested=int(f.resultant(nmod_poly(v,p)))*pow(int(den%p),Phi.degree(),p)%p
                assert tested==R%p
            results.append(R)
        assert [R.bit_length() for R in results]==expected
        assert results[0].gcd(results[1])==1
        print(q*q*t,"two exact row norms",expected,"bits: gcd 1",flush=True)


if __name__=="__main__":
    anchored_sec()
    low_pair()
    low_growth_cap()
    cauchy_cap()
