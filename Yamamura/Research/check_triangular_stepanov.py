from math import gcd, isqrt, lcm
from sympy import Poly, Symbol, isprime, n_order, nextprime, primitive_root
from sympy.core.intfunc import integer_nthroot

x=Symbol('x')
def params(n,k):
    t=int(integer_nthroot(4*k*n,3)[0]); A=t*t//(4*k); C=t; D=2*A; T=3*t//2-1
    assert A>0 and A*C<=n and T>=C-1 and D<=n
    assert A*(C*(T+1)-C*(C-1)//2)>k*(A*D+D*(D-1)//2)
    return A,C,D,T

def bound(n,k=1):
    A,C,D,T=params(n,k)
    return (A-1+n*T)//D

def old(n):
    t=int(integer_nthroot(2*n,3)[0]); A=t*t//2
    return (A-1+n*(3*t-2))//(2*A)

def hard(n):
    k=n.bit_length()-1
    return 6*(1<<k)<=4*n<7*(1<<k)

def step(poly,p,n):
    out={}
    def add(a,b,c,v):
        key=(a,b,c);out[key]=(out.get(key,0)+v)%p
    for (a,b,c),v in poly.items():
        add(a,b,c,(a+n*b)*v); add(a+1,b,c,-(a+n*b)*v)
        if c:
            add(a+1,b,c-1,c*v);add(a+1,b+1,c-1,-c*v)
    return {key:v for key,v in out.items() if v}

def nullvec(rows,cols,p):
    rows=[r[:] for r in rows if any(r)]; piv=[];i=0
    for j in range(cols):
        q=next((q for q in range(i,len(rows)) if rows[q][j]),None)
        if q is None:continue
        rows[i],rows[q]=rows[q],rows[i]; inv=pow(rows[i][j],-1,p)
        rows[i]=[(v*inv)%p for v in rows[i]]
        for k in range(i+1,len(rows)):
            a=rows[k][j]
            if a: rows[k]=[(v-a*w)%p for v,w in zip(rows[k],rows[i])]
        piv.append(j);i+=1
        if i==len(rows):break
    free=next(j for j in range(cols) if j not in piv);v=[0]*cols;v[free]=1
    for i,j in reversed(list(enumerate(piv))):v[j]=-sum(a*b for a,b in zip(rows[i],v))%p
    return v

def aux_check(n,p,pairs,c0):
    k=len(pairs);A,C,D,T=params(n,k)
    mons=[(a,b,c) for c in range(C) for b in range(T-c+1) for a in range(A)]
    rows=[]
    for u,v in pairs:
        states=[{mon:1} for mon in mons]
        for j in range(D):
            block=[[0]*len(mons) for _ in range(A+j)]
            for i,st in enumerate(states):
                for (a,b,c),w in st.items():block[a][i]=(block[a][i]+w*pow(v,b,p)*pow(u,c,p))%p
            rows.extend(block);states=[step(st,p,n) for st in states]
    coeff=nullvec(rows,len(mons),p)
    assert all(sum(a*b for a,b in zip(row,coeff))%p==0 for row in rows)
    f=Poly(c0+sum(pow(i,-1,p)*x**i for i in range(1,n+1)),x,modulus=p)
    psi=Poly(0,x,modulus=p)
    powers=[f**c for c in range(C)]
    for (a,b,c),v in zip(mons,coeff):
        if v:psi+=Poly(v*x**(a+n*b),x,modulus=p)*powers[c]
    assert not psi.is_zero and psi.degree()<=A-1+n*T
    for u,v in pairs:
        h=(f-u).gcd(Poly(x**n-v,x,modulus=p));h=h.quo(h.gcd(Poly(x*(x-1),x,modulus=p)))
        assert psi.rem(h**D).is_zero
        assert h.degree()<=bound(n,k)
    return len(mons),len(rows)

if __name__=='__main__':
    for n in range(4,1001):
        for k in range(1,isqrt(n)+1):params(n,k)
    for n,p,pairs,c0 in [(9,19,[(0,1)],1),(16,17,[(0,1),(1,2)],0),(25,31,[(0,1)],1),(27,31,[(0,1),(2,3)],0),(49,53,[(0,1)],1)]:
        print('aux',n,p,aux_check(n,p,pairs,c0))
    q,r=1607,3259;n=(q*r)**2;p=246948369381773;d=n
    assert hard(n) and all(isprime(z) for z in [q,r,p]) and p>n
    B=int(n_order(p,q*r));f=int(n_order(p,n));J=f//B
    assert f%2==1 and (J+1)*f<=n and bound(n)<f<=old(n)
    print('above-degree exclusion',n,p,B,J,f,old(n),bound(n))
    q=1019;n=(5*q)**2;p=25453;m=n//p
    assert hard(n) and isprime(p) and isprime(q) and p*p>n and n%p and m==q
    f=int(n_order(p,q));assert f%2 and bound(m)<f<=m-1
    H=Poly(sum(pow(i,-1,p)*x**i for i in range(1,m+1)),x,modulus=p)
    Phi=Poly(sum(x**i for i in range(q)),x,modulus=p)
    assert H.gcd(Phi).degree()==0
    print('nonexact band exclusion',n,p,m,f,bound(m))
    s=85293;n=s*s;p=2424965351
    assert hard(n) and isprime(p) and 2*p<=n<3*p and p*p>n and gcd(p,n)==1
    v=(pow(2,n,p)+1)*pow(3,-1,p)%p
    assert pow(v,(p-1)//2,p)==p-1
    print('independent band-two witness',s,n,p,v)
    print('PASS')
