"""Cross-packet support using only the target norm residue modulo an anchor."""
from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from math import lcm
from pathlib import Path
from runpy import run_path
from time import monotonic

from flint import fmpz, fmpz_poly as Z, nmod_poly
from sympy import cyclotomic_poly, Symbol

RAMIFIED_SHA = "1f316f4a38f399338a3e56f3900b1706c52a19fcaa819632ade51f8c5aea425b"
TENSOR_SHA = "3aeb4b281f2195439d982e22b2e7f333afeb312ea118f28ef8ff38ecaef9ed30"


def modular_norm(api, n, d, M, L, trace=False):
    """Use only the integral tensor's +, -, * and exponent permutations."""
    assert M > 1 and n % d == 0
    norm = api["norm"]
    env = norm.__globals__
    saved = env["tensor"]

    class ModularTensor(api["Tensor"]):
        def reduce_cyclic(self, coefficients):
            r = super().reduce_cyclic(coefficients)
            return Z([x % M for x in r])

    env["tensor"] = lru_cache(maxsize=32)(ModularTensor)
    try:
        a = api["harmonic"](n,d,L)
        if d % 9 == 0:
            # Drop the first cubic axis before constructing any full
            # norm-product at conductor d. No exact integer top norm.
            m = d//3
            T = env["tensor"](m)
            u,v,w = [T.reduce(Z(a.coeffs()[j::3])) for j in range(3)]
            del a
            def mul(x,y):
                return T.reduce_cyclic(T.conv(x,y))
            def shift(x,k):
                return T.reduce(x.left_shift(k))
            def cube(x):
                return mul(x,mul(x,x))
            r = T.reduce(cube(u) + shift(cube(v),1) + shift(cube(w),2)
                         - 3*shift(mul(u,mul(v,w)),1))
            if trace:
                print("cubic axis",d,"to",m,"bits",r.height_bits(),flush=True)
            d,a = m,r
        return norm(d,(a,),trace=trace)[0] % M
    finally:
        env["tensor"] = saved


def anchored_three(api, n, d, M, L, x, trace=False):
    """Split the order-3 axis over the anchor; retain the two orientations."""
    Q = 9 if d%9==0 else 3
    assert d%Q==0 and (d//Q)%3 and (x*x+x+1)%M==0
    assert (2*x+1).gcd(M)==1
    m=d//Q
    norm=api["norm"]
    env=norm.__globals__
    saved=env["tensor"]

    class ModularTensor(api["Tensor"]):
        def reduce_cyclic(self, coefficients):
            return Z([a%M for a in super().reduce_cyclic(coefficients)])

    env["tensor"]=lru_cache(maxsize=32)(ModularTensor)
    try:
        T=env["tensor"](m)
        def mul(a,b):
            return T.reduce_cyclic(T.conv(a,b))
        def cube(a):
            return mul(a,mul(a,a))
        y=x*x%M
        # First aggregate into the nine t-exponent sections, Y^m=1.
        sec=[[0]*m for _ in range(Q)]
        sec[0][0]=L
        for j in range(1,n+1):
            sec[j%Q][j%m]+=L//j
        slots=[T.reduce(Z(a)) for a in sec]
        del sec
        out=[]
        for t,z in ((x,y),(y,x)):
            if Q==3:
                v=T.reduce(slots[0]+t*slots[1]+z*slots[2])
            else:
                a,b,c=[T.reduce(slots[j]+t*slots[3+j]+z*slots[6+j]) for j in range(3)]
                v=T.reduce(cube(a)+t*cube(b)+z*cube(c)-3*t*mul(a,mul(b,c)))
            if trace:
                print("oriented order-three axis",d,"to",m,"bits",v.height_bits(),flush=True)
            out.append(norm(m,(v,),trace=trace)[0]%M)
        return tuple(out)
    finally:
        env["tensor"]=saved


def cyclo(d):
    x = Symbol("x")
    return Z(list(reversed([int(a) for a in cyclotomic_poly(d,x,polys=True).all_coeffs()])))


def controls(api):
    # Includes a leading-degree drop mod 8, non-squarefree composite
    # moduli and mixed/wild source conductors.
    cases = [(25,5),(25,25),(49,49),(81,9),(81,27),(441,21),(441,63)]
    num = 0
    for n,d in cases:
        L=lcm(*range(1,n+1))
        P,A = cyclo(d),api["harmonic"](n,d,L)
        full = P.resultant(A)
        for M in (8,45,121,143,3315):
            assert modular_norm(api,n,d,fmpz(M),L) == full % M
            num += 1
    for n,d in [(81,9),(441,21),(441,63),(3969,441)]:
        L=lcm(*range(1,n+1))
        M=fmpz(7*13)
        # Two orthogonal cyclotomic factors over the same composite ring.
        a,b=anchored_three(api,n,d,M,L,fmpz(16))
        assert a*b%M == modular_norm(api,n,d,M,L)
        num+=1
    print("independent exact-resultant or unsplit controls",num,flush=True)


def evalmod(P,r,M):
    x=fmpz(0)
    for a in reversed(P.coeffs()):
        x=(x*r+a)%M
    return x


def anchor(api,n,d,L):
    P,A=cyclo(d),api["harmonic"](n,d,L)
    W,J,Jx=api["norm"](d,(A,Z([1]),Z([0,1])))
    assert W==P.resultant(A)
    M=api["good_part"](abs(W),n)
    assert M>1 and M.gcd(J)==1
    r=(Jx*pow(J,-1,M))%M
    assert evalmod(P,r,M)==evalmod(A,r,M)==0
    return M,r


def actual_pair(api,n,L):
    M7,r7=anchor(api,n,7,L)
    M21,r21=anchor(api,n,21,L)
    assert M7.gcd(M21)==43 and M7%(43**2) and M21%(43**2)
    assert M7.gcd(modular_norm(api,n,21,M7,L))==43
    assert (r7%43,r21%43)==(35,15)
    assert pow(int(r7),7,43)==pow(int(r21),21,43)==1
    assert pow(int(r21),7,43)!=1 and pow(int(r21),3,43)!=1
    print("actual singleton anchors",7,21,"common 43; jet roots",35,15,flush=True)


def audit(api, ds):
    n=231**2
    L=lcm(*range(1,n+1))
    M,x=anchor(api,n,3,L)
    actual_pair(api,n,L)
    assert M.bit_length()==153943
    a=api["harmonic"](n,3,L)%cyclo(3)
    b=a[1]
    assert b.gcd(M)==1 and (-a[0]*pow(b,-1,M))%M==x
    assert (x*x+x+1)%M==0
    print("degree",n,"anchor",3,"bits",M.bit_length(),"sha",api["digest"](M),flush=True)
    for d in ds:
        s=monotonic()
        if d%3==0:
            w0,w1=anchored_three(api,n,d,M,L,x,trace=True)
            w=w0*w1%M
            print("orientations",d,M.gcd(w0),M.gcd(w1),flush=True)
        else:
            w=modular_norm(api,n,d,M,L,trace=True)
        result=M.gcd(w)
        print("cut",3,d,"gcd",result,"residue sha",api["digest"](w),
              "seconds",round(monotonic()-s,3),flush=True)
        assert result==1


def ramified_111():
    n,p=111**2,37
    N=p*p
    m=n//N
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,m+1)],p)
    Y=nmod_poly([0,1],p)
    assert H.gcd(Y**m-1)==Y-26 and H(1)!=0
    regular=int(((Y**m-1)//((Y-1)*(Y-26))).resultant(H))
    assert regular==10
    x=pow(26,p,N)
    assert pow(x,m,N)==1
    a=[]
    power=1
    for j in range(1,n+1):
        t,v=j,N
        while t%p==0:
            t//=p
            v//=p
        power=power*x%N
        a.append(v*pow(t,-1,N)*power%N)
    assert sum(a)%N==27*p
    for d in (p,N):
        c=[0]*d
        for j,t in enumerate(a,1):
            c[j%d]=(c[j%d]+t)%N
        phi=nmod_poly([int(j%(d//p)==0) for j in range(d-d//p+1)],N)
        T=nmod_poly([1,1],N)
        A=(nmod_poly(c,N)%phi).compose(T)
        e=phi.degree()
        assert int(A[0])==27*p
        assert all(not u or (i+(e if int(u)%p==0 else 0)>e)
                   for i,u in enumerate(A.coeffs()[1:],1))
    unit=regular*27%p
    assert unit==11 and N%2==1
    print("actual ramified collider",n,p,"root",26,"depth",N,"unit",unit,flush=True)


def small_anchor_screen(path):
    assert sha256(path.read_bytes()).hexdigest()==RAMIFIED_SHA
    h=run_path(str(path))
    nroots=0
    match=[]
    unsupported=[]
    low_square_failure=[]
    other=[]
    for s in range(3,232,2):
        n=s*s
        if not h["q3"](n):
            continue
        nroots+=1
        AB=[1,1]
        for p in h["primes_to"](n//3):
            if p==2:
                continue
            if s%p==0:
                try:
                    c=h["degree_prime"](n,p)
                except AssertionError:
                    unsupported.append((s,p))
                    break
                if min(c[1])>0 and not c[4]:
                    low_square_failure.append((s,p))
                    break
                # In this helper's supported degree-prime sector all
                # ramified signs are (+,+), colliding or not.
                assert c[5]==(1,1)
            else:
                c=h["collision"](n,p)
                if c is None:
                    continue
                if c[0]=="unresolved":
                    unsupported.append((s,p))
                    break
                if not c[0]:
                    low_square_failure.append((s,p))
                    break
                AB[0]*=c[1][0]
                AB[1]*=c[1][1]
        else:
            (match if AB==[-1,1] else other).append(s)
    assert nroots==27 and match==[231] and unsupported==[(111,37)]
    print("low search",nroots,"matching",match,"unresolved",unsupported,
          "local square failures",low_square_failure,"other products",other,flush=True)


if __name__=="__main__":
    ap=ArgumentParser(__doc__)
    ap.add_argument("--tensor",type=Path,required=True)
    ap.add_argument("--ramified",type=Path)
    ap.add_argument("--targets",type=int,nargs="*",default=[])
    a=ap.parse_args()
    assert sha256(a.tensor.read_bytes()).hexdigest()==TENSOR_SHA
    api=run_path(str(a.tensor))
    controls(api)
    ramified_111()
    if a.ramified:
        small_anchor_screen(a.ramified)
    if a.targets:
        audit(api,a.targets)
