"""Replay the finite quotient-norm certificate; optional independent SymPy resultants."""
import argparse
from math import gcd, log

NEG = {
    2: [],
    3: [9,73,81,121,153,169,217,225,241],
    4: [81,145,169,193,225,241,265],
    5: [9,25,73,121,153,169,217,265],
    6: [9,49,73,81,97,121,153,217,225,241],
    7: [49,73,121,169,193,217,241],
}
ZERO = {7: [9,81,153,225]}


def mul(a, b, f, p):
    d = len(f)-1
    c = [0]*(2*d-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j]+x*y)%p
    for i in range(2*d-2,d-1,-1):
        for j in range(d):
            c[i-d+j] = (c[i-d+j]-c[i]*f[j])%p
    return c[:d]


def det(a, p):
    a = [r[:] for r in a]
    v = 1
    for i in range(len(a)):
        j = next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:
            return 0
        if j != i:
            a[i],a[j] = a[j],a[i]
            v = -v
        v = v*a[i][i]%p
        for j in range(i+1,len(a)):
            t = a[j][i]*pow(a[i][i],-1,p)%p
            a[j] = [(x-t*y)%p for x,y in zip(a[j],a[i])]
    return v%p


def norm(a,f,p):
    d = len(f)-1
    cols = [mul(a,[int(i==j) for i in range(d)],f,p) for j in range(d)]
    return det([list(r) for r in zip(*cols)],p)


def quotient(m,p):
    d = m-1
    f = [m*pow(k,-1,p)%p for k in range(1,m+1)]
    one = [1]+[0]*(d-1)
    x = [-f[0]%p] if d==1 else [0,1]+[0]*(d-2)
    return f,one,x


def table(m):
    p=17
    f,one,x=quotient(m,p)
    a=one[:]
    g=[0]*(m-1)
    out=[]
    for _ in range(288):
        out.append(norm(g,f,p))
        g=[(u+v)%p for u,v in zip(g,a)]
        a=mul(a,x,f,p)
    assert a==one and not any(g)
    return out


def leading(n,p):
    q=1
    while q*p<=n:
        q*=p
    return q,n//q


def normalized_residue(n,p):
    q,m=leading(n,p)
    assert q>=p
    if m==1:
        return 1
    f,one,x=quotient(m,p)
    d=m-1
    def add(a,b):
        return [(u+v)%p for u,v in zip(a,b)]
    def pg(k):
        if k==0:
            return one,[0]*d
        a,b=pg(k//2)
        b=add(b,mul(a,b,f,p))
        a=mul(a,a,f,p)
        if k%2:
            b=add(b,a)
            a=mul(a,x,f,p)
        return a,b
    return norm(pg(n)[1],f,p)*pow(m,-(n-1),p)%p


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--sympy",action="store_true")
    args=parser.parse_args()
    odd=[s for s in range(1,288,2)]
    units=[s for s in range(288) if gcd(s,288)==1]
    residues=sorted({s*s%288 for s in odd})
    tables={}
    counts=[]
    prime_counts=[]
    for m in range(2,8):
        t=tables[m]=table(m)
        c=lambda n:pow(t[n],8,17)
        assert [n for n in residues if c(n)==16]==NEG[m]
        assert [n for n in residues if c(n)==0]==ZERO.get(m,[])
        counts.append(sum(c(s*s%288)==16 for s in odd))
        prime_counts.append(sum(c(s*s%288)==16 for s in units))
    assert counts==[0,88,64,72,96,56]
    assert prime_counts==[0,40,40,48,48,56]
    for cs,den in [(counts,144),(prime_counts,96)]:
        density=sum(c/den*log((m+1)/m)/log(17) for m,c in enumerate(cs,2))
        print("density",density,"dyadic intersection",density*log(7/6)/log(2))
    n=157**2
    q=1<<(n.bit_length()-1)
    assert 6*q<4*n<7*q
    assert [normalized_residue(n,p) for p in (3,5,7,11,13,17)]==[1,1,1,1,4,12]
    print("six-prime example passed",n)
    if args.sympy:
        import sympy as S
        x=S.symbols("x")
        p=17
        checked=0
        for s in range(3,50,2):
            n=s*s
            q,m=leading(n,p)
            if q==1 or not 2<=m<=7:
                continue
            a=[]
            for k in range(1,n+1):
                d=k
                v=1
                while d%p==0:
                    d//=p
                    v*=p
                a.append((q//v)*pow(d,-1,p)%p)
            F=S.Poly.from_list(a[::-1]+[q%p],x,modulus=p)
            G=S.Poly.from_list([1]*n,x,modulus=p)
            actual=int(G.resultant(F))%p
            expected=tables[m][n%288]*pow(m,-(n-1),p)%p
            assert actual==expected,(s,m,actual,expected)
            checked+=1
        assert checked==15
        print("independent full polynomial resultants",checked)


if __name__=="__main__":
    main()
