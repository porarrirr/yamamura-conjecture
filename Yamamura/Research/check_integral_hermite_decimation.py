#!/usr/bin/env python3
"""Exact tests for integral Euler-jet decimation and scalar content recovery.

No CAS, root order heuristics, or approximation in the computation. An
unramified relative cubic at conductor 9 is checked independently by its
ordinary quadratic-times-cubic determinant.
"""
from math import comb, gcd, isqrt, lcm
from random import Random


def prime(n):
    return n > 1 and all(n%q for q in range(2,isqrt(n)+1))


def valuation(x,p,cap=None):
    if not x:
        if cap is None:
            raise ValueError("integer valuation of zero")
        return cap
    e=0
    while x%p==0 and (cap is None or e<cap):
        x//=p
        e+=1
    return e


def evaluate(a,y,q):
    out=0
    for c in a[::-1]:
        out=(out*y+c)%q
    return out


def euler(a,k):
    return [c*j**k for j,c in enumerate(a)]


def rows(t,m):
    D=lcm(*range(1,t*m+1))
    return [[D if i==0 else 0]+[D//(t*(k+1)-i) for k in range(m)] for i in range(t)]


def compressed_jet(rows):
    t=len(rows)
    w=[(-1)**(t-1-i)*comb(t-1,i) for i in range(t)]
    C=[sum(w[i]*v for i,v in enumerate(col)) for col in zip(*rows)]
    return w,[euler(C,j) for j in range(t)]


def check_jet(P,y,p,b):
    t=len(P)
    q=p**b
    w,J=compressed_jet(P)
    vv=[evaluate(row,y,q) for row in P]
    jj=[evaluate(row,y,q) for row in J]
    for j in range(t):
        assert (t**j*jj[j]-sum(w[i]*i**j*vv[i] for i in range(t)))%q==0
    old=gcd(q,*vv)
    assert old==gcd(q,*jj)
    return old


# Quadratic integer arithmetic in Z[y]/(y²+y+1).
def add(z,w):
    return (z[0]+w[0],z[1]+w[1])


def mul(z,w):
    a,b=z
    c,d=w
    return (a*c-b*d,a*d+b*c-b*d)


def scale(u,z):
    return (u*z[0],u*z[1])


def yfold(P):
    ret=(0,0)
    period=[(1,0),(0,1),(-1,-1)]
    for k,c in enumerate(P):
        ret=add(ret,scale(c,period[k%3]))
    return ret


def norm(z):
    a,b=z
    return a*a-a*b+b*b


def cube(z):
    return mul(mul(z,z),z)


def outer_cubic(rows):
    # Order i=0,1,2 is r=3,2,1.
    Y=(0,1)
    A,B,C=mul(Y,yfold(rows[0])),yfold(rows[2]),yfold(rows[1])
    return norm(add(add(cube(A),mul(Y,cube(B))),
        add(mul(mul(Y,Y),cube(C)),scale(-3,mul(Y,mul(mul(A,B),C))))))


def lift_phi3_root(p,b,y):
    p_power=p
    for _ in range(1,b):
        y+=p_power*(-((y*y+y+1)//p_power)*pow(2*y+1,-1,p)%p)
        p_power*=p
    assert (y*y+y+1)%p_power==0
    return y


def pencil_gcd(rows):
    # Degree at most 2*(t-1); values on that many plus one grid points.
    A=list(map(yfold,rows))
    vals=[]
    for u in range(2*(len(A)-1)+1):
        z=(0,0)
        for k,a in enumerate(A):
            z=add(z,scale(u**k,a))
        vals.append(norm(z))
    return gcd(*vals)


def common_depth(rows,p,b,y):
    return min(valuation(evaluate(a,y,p**b),p,b) for a in rows)


def content_case(rows,p,b):
    roots=[lift_phi3_root(p,b,y) for y in range(p) if (y*y+y+1)%p==0]
    assert len(roots)==2
    expected=sum(common_depth(rows,p,b,y) for y in roots)
    v=valuation(pencil_gcd(rows),p,b)
    assert v==min(b,expected)
    return v


def main():
    rng=Random(20261210)
    contrasts=positive=harmonic=0
    for t in (3,5,7,11):
        for m in (3,5,7,9,15,21):
            P=rows(t,m)
            for b in range(1,9):
                p=next(q for q in range(t*m+1,t*m+200) if prime(q))
                y=rng.randrange(p**b)
                check_jet(P,y,p,b)
                harmonic+=1
    for t in (2,3,5,7):
        p=next(q for q in range(t+1,100) if prime(q))
        y=2
        for depth in range(1,7):
            Q=[comb(t,k)*(-y)**(t-k) for k in range(t+1)]
            Q[0]+=p**depth
            P=[[v*prod_excluding(t,i,k) for k,v in enumerate(Q)] for i in range(t)]
            assert check_jet(P,y,p,depth+2)==p**depth
            positive+=1
    # Separate resultants detect 7 at different roots. The aligned
    # vector ideal has no 7, correctly recovered by the pencil.
    separate=[[-2,1],[-4,1]]
    assert gcd(*(norm(yfold(a)) for a in separate))%7==0
    assert content_case(separate,7,5)==0
    contrasts+=1
    # Synthetic depths at both different roots, plus randomized controls.
    for b in range(2,8):
        y=lift_phi3_root(7,b,2)
        for a in range(1,b):
            P=[[-y+7**a,1],[7**a*13,7**a]]
            assert content_case(P,7,b)==a
            contrasts+=1
    for _ in range(80):
        rr=[[rng.randrange(-30,31) for _ in range(5)] for j in range(3)]
        content_case(rr,13,5)
        contrasts+=1
    # Strict actual example: only keeping the zeroth decimation row
    # would flag p=13 at n=d=9, whereas the aligned content is a unit.
    P0=rows(3,3)
    assert norm(yfold(P0[0])) == 4841200 and norm(yfold(P0[0]))%13==0
    assert outer_cubic(P0)%13!=0 and content_case(compressed_jet(P0)[1],13,4)==0
    actual=actual_positive=0
    for m in range(3,61,6):
        P=rows(3,m)
        R=outer_cubic(P)
        J=compressed_jet(P)[1]
        for p in (q for q in range(3*m+1,3*m+41) if q%9 in (4,7) and prime(q)):
            dep=valuation(R,p)
            actual_positive+=bool(dep)
            assert dep==3*content_case(J,p,4)
            assert content_case(P,p,4)==content_case(J,p,4)
            actual+=1
    print(f"{harmonic} actual-row jet comparisons; {positive} exact positive-depth controls")
    print(f"{contrasts} aligned-content controls and {actual} independent actual cubic comparisons (positive: {actual_positive}) PASS; n=9,p=13 separates the zeroth row")


def prod_excluding(t,i,k):
    z=1
    for j in range(t):
        if j!=i:
            z*=t*k-j
    return z


if __name__=="__main__":
    main()
