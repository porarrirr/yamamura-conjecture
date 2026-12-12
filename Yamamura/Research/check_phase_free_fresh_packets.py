"""Exact odd-p geometric erasure and dyadic stabilized norm checks."""
from math import lcm,gcd
from flint import nmod_poly,fmpz_poly


def size(n,p):
    P,a=1,0
    while P*p<=n:P*=p;a+=1
    return P,a,n//P


def geom(Y,q,H):
    """Return Y^q and 1+...+Y^(q-1) in the small digit quotient."""
    if q==0:return Y**0,Y-Y
    Z,G=geom(Y,q//2,H)
    Q=Z*Z%H
    W=G*(1+Z)%H
    return (Q*Y%H,(W+Q)%H) if q%2 else (Q,W)


def odd_packets(m,q,e,p):
    n=m*q**e
    P,a,b=size(n,p)
    assert a>=1 and gcd(m,q)==1 and m%2 and q%2
    C=p*lcm(*(p**i-1 for i in range(1,b)))
    assert q%C in (1,C-1)
    sign=1 if q%C==1 else -1
    X=nmod_poly([0,1],p)
    H=X*nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
    val=[]
    for i in range(1,e+1):
        s=m*q**(i-1)
        deg=s*(q-1)
        _,D=geom(X.pow_mod(s,H),q,H)
        v=pow(pow(b,-1,p),deg-D.degree(),p)*int(H.resultant(D))%p
        want=pow(b,-deg-(s if sign==-1 else 0),p)
        assert v==want and v
        if n<=100000:
            # Separate dense path: reduce the actual normalized A_n over
            # all rows, not by applying the root-wise erasure theorem.
            a0=[0]*(b*P+1)
            for j in range(1,b+1):a0[j*P]=pow(j,-1,p)
            coeff=[0]*(deg+1)
            for j in range(q):coeff[j*s]=1
            B=nmod_poly(coeff,p)
            F=nmod_poly(a0,p)
            assert int(B.resultant(F))==v
        val.append(v)
    print('odd p, n, degree digit, sign choice, packet residues',p,n,b,sign,val,flush=True)
    return val


def dyadic_digit(t,h):
    P=2**(h-1)
    mu=2**h
    F=[0]
    for j in range(1,t+1):
        d=j;k=P
        while d%2==0:d//=2;k//=2
        F.append(k*pow(d,-1,mu)%mu)
    return fmpz_poly(F)


def norm_mod(F,d,h):
    X=fmpz_poly([0,1])
    return int((X**d-1).resultant(F))%(2**h)


def dyadic_checks():
    tray=[]
    for t in range(4,8):
        H=dyadic_digit(t,3)
        M=[norm_mod(H,d,3) for d in (1,3,5,7,9,17)]
        assert M[3:]==[1 if t<=5 else 5]*3
        sig=M[3]*pow(M[0],-1,8)%8
        assert sig==[3,7,1,5][t-4]
        tray.append(tuple(M[:4])+(sig,))
    counter=None
    control=0
    for h in range(3,7):
        base=2**(h-1)
        L=(h-1)*(base-1)
        for d in (L+1,L+5,L+9):
            m=d|1
            for t in (base,base+base//2,2*base-1):
                H=dyadic_digit(t,h)
                u=norm_mod(H,m,h)
                for q in (3,5,7,11):
                    v=norm_mod(H,m*q,h)
                    assert gcd(u,2)==1 and v==pow(u,q,2**h)
                    w=v*pow(u,-1,2**h)%(2**h)
                    if q%2**max(1,h-2)==1:assert w==1
                    if h==4 and w!=1 and counter is None:counter=m,q,t,w
                    control+=1
    assert counter is not None
    H=dyadic_digit(13,4)  # actual n=441=49*3², strict Q3
    assert norm_mod(H,147,4)*pow(norm_mod(H,49,4),-1,16)%16==9
    print('mod-8 trace table (D=1,3,5,>=7,critical)',tray,flush=True)
    print('dyadic power comparisons',control,'mod-16 nontrivial packet control',counter,flush=True)


if __name__=='__main__':
    assert odd_packets(1,5,2,3)==[2,2]
    assert odd_packets(9,5,2,3)==[2,2]  # 3 divides the degree
    assert odd_packets(9,13,2,3)==[1,1]  # also ramified
    for data in [(1,19,2,5),(1,41,2,5),(1,239,2,5),(1,241,2,5),(25,239,2,5),(1,5,4,3)]:
        odd_packets(*data)
    dyadic_checks()
