from math import gcd, lcm
from random import Random


def neighbors(H, r, s):
    b = next(b for b in range(H+1, H+s+1) if (b*r-1) % s == 0)
    d = next(d for d in range(H+1, H+s+1) if (d*r+1) % s == 0)
    a, c = (b*r-1)//s, (d*r+1)//s
    k = (b+d)//s
    assert a+c == k*r and b+d == k*s and b*r-a*s == c*s-d*r == 1
    return a,b,c,d,k


def content(p, A, B, u, v):
    return p**sum(min(u*x,v*y) for x in A for y in B)


def parity_index(p, A, B):
    H=max(1,*A,*B)
    W=1
    for r in range(1,H+1,2):
        for s in range(1,H+1,2):
            if gcd(r,s)!=1: continue
            a,b,c,d,k=neighbors(H,r,s)
            N=content(p,A,B,s,r)**k
            D=content(p,A,B,b,a)*content(p,A,B,d,c)
            assert N%D==0
            W*=N//D
    return W


def vp(n,p):
    k=0
    while n%p==0:
        n//=p;k+=1
    return k


def main():
    count=0
    for H in range(1,31):
        for r in range(1,H+1):
            for s in range(1,H+1):
                if gcd(r,s)!=1:continue
                a,b,c,d,k=neighbors(H,r,s)
                for x in range(H+1):
                    for y in range(H+1):
                        z=k*min(s*x,r*y)-min(b*x,a*y)-min(d*x,c*y)
                        assert z==(gcd(x,y) if x>0 and y>0 and s*x==r*y else 0)
                        count+=1
    rng=Random(913)
    for _ in range(200):
        A=[rng.randrange(7) for i in range(rng.randrange(1,6))]
        B=[rng.randrange(7) for i in range(len(A))]
        W=parity_index(29,A,B)
        assert content(29,A,B,1,1)%W==0
        assert vp(W,29)%2==(sum(A)*sum(B))%2
        assert vp(W,29)==sum(gcd(x,y) for x in A for y in B if x*y and (x//gcd(x,y))%2 and (y//gcd(x,y))%2)
    A,B=[1,1,0],[0,0,2]
    assert content(29,A,B,1,1)==29**2 and parity_index(29,A,B)==1
    assert parity_index(29,[1,2,0],[0,0,3])==29
    print(f'PASS {count} scalar cells; 200 integer-content models; 2 strict controls')

    # Independent actual-norm controls; these are previously covered degrees.
    import sympy as S
    x=S.symbols('x')
    for q,bits in [(3,[22,68]),(5,[138,693]),(7,[427,2998])]:
        n=q*q;L=lcm(*range(1,n+1))
        A=S.Poly(L+sum(L//i*x**i for i in range(1,n+1)),x)
        ns=[]
        for d in [q,n]:
            f=S.Poly(S.cyclotomic_poly(d,x),x)
            ns.append(int(f.resultant(A.rem(f))))
        assert [z.bit_length() for z in ns]==bits and gcd(*ns)==1
        print(q,bits,gcd(*ns))

if __name__=='__main__': main()
