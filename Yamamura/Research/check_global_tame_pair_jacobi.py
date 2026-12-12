#!/usr/bin/env python3
"""Factor-free Hasse chart on balanced tame pairs, with repeated chart moduli."""
from math import gcd, isqrt, lcm
from pathlib import Path
from hashlib import sha256
import importlib.util
from flint import fmpz, fmpz_mat, fmpz_poly, fmpz_mod_poly_ctx


class SplitModulus(Exception):
    pass


def jacobi(a, m):
    z=int(fmpz(a).jacobi(m))
    assert z in (-1,1)
    return z


def chart(n, Bcoeff, m):
    """Output Jacobi signs (first residual marker, second) on a modulus.
    For depth certification use the full B modulo m.
    n can be shortened by verified stationary and leading-unit periods."""
    assert n>=3 and n%2 and m>1 and m%2
    C=fmpz_mod_poly_ctx(m)
    X=C([0,1])

    def monic(H):
        c=int(H.leading_coefficient())
        g=gcd(c,m)
        if g>1:
            assert g!=m
            raise SplitModulus(g)
        return H*pow(c,-1,m)
    try:
        B=C(Bcoeff)
        H=monic(B)
        # Geometric G_n modulo B, even on its possible root at 1.
        w=X%H; z=C([1])%H
        up=C([1]); sp=C([0])
        k=n
        while k:
            if k&1:
                sp=(sp+up*z)%H
                up=up*w%H
            z=z*(1+w)%H
            w=w*w%H
            k//=2
        f=H;r=sp
        while r:
            r=monic(r)
            f,r=r,f%r
        g=f
        assert (B%g).is_zero() and (sp%g).is_zero()
        assert g.degree()==2 and gcd(int(g(1)),m)==1
        j=B//g
        rdeg=n-3
        if j.degree()==0:
            rho=pow(int(j[0]),rdeg,m)
        else:
            J=monic(j);D=(X-1)*g
            R,rem=divmod(X.pow_mod(n,J*D)-1,D)
            assert not rem and R
            # Formal lift of the short resultant; it is safe even if
            # the lead coefficient of R drops further modulo a factor.
            u=fmpz_poly(list(map(int,j.coeffs())))
            v=fmpz_poly(list(map(int,R.coeffs())))
            rho=pow(int(j.leading_coefficient()),rdeg-R.degree(),m)*int(u.resultant(v))%m
        return [(m,jacobi(int(g(1))*rho,m),jacobi(rho,m))]
    except SplitModulus as ex:
        v=m; hint=int(ex.args[0])
        while (k:=gcd(v,hint))>1:
            v//=k
        if v==1:
            raise ValueError("pivot nonunit at every prime of this chart; not certified")
        u=m//v
        assert gcd(u,v)==1
        return chart(n,Bcoeff,u)+chart(n,Bcoeff,v)


def combine(eta, boxes):
    a=b=eta
    for _,u,v in boxes:
        a*=u;b*=v
    return a,b


def complete_pair_modulus(n,W,J):
    C=gcd(int(W),int(J)); assert C%2
    # This version handles complete tame support. If degree primes
    # occur, remove their saturation and use the separate local theorem.
    assert gcd(C,n)==1
    remaining=int(W)
    while (h:=gcd(remaining,C))>1:
        remaining//=h
    supported=int(W)//remaining
    R=isqrt(supported)
    assert R*R==supported and gcd(R,remaining)==1
    # R can have repeated prime factors; the lifted chart certifies equal depths.
    return C,R,remaining


def actual_25():
    n=25;L=lcm(*range(1,n+1))
    coeff=[L]+[L//i for i in range(1,n+1)]
    H=fmpz_poly([1]*n)
    A=fmpz_poly(coeff)
    X=fmpz_poly([0,1]);P=-A%H
    cols=[]
    for _ in range(n-1):
        a=P.coeffs();cols.append(a+[0]*(n-1-len(a)))
        P=P*X%H
    WJ=fmpz_mat(list(map(list,zip(*cols)))).charpoly()
    C,R,out=complete_pair_modulus(n,WJ[0],WJ[1])
    assert C==31 and R==31
    eta=jacobi(out,R)
    boxes=chart(n,coeff,R)
    assert eta==-1 and combine(eta,boxes)==(1,-1)
    print("complete actual collision support n=25", "radical",R,
          "angular product",eta,"full signs",combine(eta,boxes))


def three_marked_sites():
    K=11119682142588319881194177366432206922787803033204093513829016402424939859052335
    P=lcm(227985784010710,16910428693272333051631086641652604545240,4635324915321488523170910)
    n=1+(K*K-1)%P
    primes=(59,131,211)
    R=59*131*211
    xs=[0]
    for j in range(1,30):
        xs.append(sum((pow(j,-1,p) if j<=b else 0)*(R//p)*pow(R//p,-1,p)
                      for p,b in zip(primes,(8,29,14)))%R)
    boxes=chart(n,xs,R)
    # All three local full angular signs are + by the exact #760 replay.
    assert sorted(boxes)==[(59,-1,1),(131,-1,-1),(211,-1,-1)]
    assert combine(1,boxes)==(-1,1)
    print("actual three marked sites",sorted(boxes),"full signs",combine(1,boxes))


def composite_chart():
    p,q=101,151
    R=p*q
    B=[0,0,1]
    for a in (p,q):
        # Use a primitive 25-th root and its square for each component.
        u=next(x for x in range(2,a) if pow(x,25,a)==1 and pow(x,5,a)!=1)
        v=u*u%a
        c=(R//a)*pow(R//a,-1,a)
        B[0]+=u*v*c
        B[1]-=(u+v)*c
    boxes=chart(25,B,R)
    assert len(boxes)==1 and boxes[0][0]==R
    print("synthetic intact composite chart",boxes[0])


def repeated_power_control():
    """Synthetic exact depth 2 at 101 and depth 1 at 151, one intact chart."""
    n=25
    primes=(101,151)
    powers=(2,1)
    R=101**2*151
    # CRT construction of a polynomial whose roots at the actual
    # stationary points have the prescribed depths.
    M=101**3*151**2
    B=[0,0,1]
    for p,t in zip(primes,powers):
        pmod=p**(t+1)
        u0=next(x for x in range(2,p) if pow(x,n,p)==1 and pow(x,5,p)!=1)
        u=pow(u0,p**t,pmod);v=u*u%pmod
        assert pow(u,n,pmod)==pow(v,n,pmod)==1
        c=(M//pmod)*pow(M//pmod,-1,pmod)
        B[0]+=(u*v+p**t)*c
        B[1]-=(u+v)*c
    P=fmpz_poly(B)
    G=fmpz_poly([1]*n)
    W=int(G.resultant(P))
    V=[0,0]
    rest=W
    for i,p in enumerate(primes):
        while rest%p==0:
            rest//=p;V[i]+=1
    assert V==[4,2] and W//rest==R*R
    all_boxes=chart(n,B,R)
    assert len(all_boxes)==1
    # Even depth at 101 contributes (+,+), independent of its unit.
    assert combine(jacobi(rest,R),all_boxes)==combine(jacobi(rest,151),chart(n,B,151))
    print("synthetic balanced exact depths (2,1), repeated intact modulus",R,
          "signs",combine(jacobi(rest,R),all_boxes))


def exact_degree_2025(path):
    """Complete actual support; uses the immutable #755 dual-jet implementation."""
    assert sha256(path.read_bytes()).hexdigest()=="c2fe3686f209813762e51012b509b68c19d6e21473ed0d754b00e8da438f029a"
    spec=importlib.util.spec_from_file_location("pinned_755_jet",path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    n=2025
    W,J,C,_=mod.exact_collision(n,True)
    Ct=C
    while (q:=Ct.gcd(n))>1:
        Ct//=q
    assert C%3==0 and C%5 and Ct==17*19*151
    rem=W
    while (q:=rem.gcd(Ct))>1:
        rem//=q
    R=(W//rem).sqrt()
    assert R*R==W//rem and R==Ct
    B0=lcm(*range(1,n+1))
    B=[B0]+[B0//i for i in range(1,n+1)]
    A=chart(n,B,int(R))
    eta=jacobi(rem,R)
    assert eta==1 and combine(eta,A)==(-1,1)
    assert all(jacobi(rem,p)==1 for p in (17,19,151))
    V=W
    r=0
    while V%3==0:r+=1;V//=3
    assert r==80 and V%3==1
    # The only nonzero root of the leading H_2 mod 3 is 1:
    # identity tame depth one from the normalized coefficient sum.
    assert n//3**6==2 and n//3**5==8
    assert sum(pow(j//3,-1,9) if j%3==0 else 3*pow(j,-1,9)
               for j in range(1,9))%9==6
    # Thus the shallow identity and unit nonidentity theorem gives (+,+).
    assert n//29**2==2 and n%29
    tail=(pow(2,n,29)+1)*pow(3,-1,29)%29
    assert tail==26 and jacobi(tail,29)==-1
    print("actual n=2025 complete support (3,17,19,151); all locally square;",
          "tame charts",A,"combined Hasse (-,+), outside 29 unit",tail)


if __name__=="__main__":
    actual_25()
    three_marked_sites()
    composite_chart()
    repeated_power_control()
    import sys
    if len(sys.argv)==2:
        exact_degree_2025(Path(sys.argv[1]))
