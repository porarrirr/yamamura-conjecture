"""Unfactored lower singleton and optional all-phase cross resultant."""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha1
from runpy import run_path
from time import monotonic

from flint import fmpz, fmpz_poly, fmpz_mod_ctx
from sympy import isprime, primitive_root

from check_q113_modular_cross import data


def evaluate(P,x,m):
    z=fmpz(0)
    for c in reversed(list(P)):
        z=(z*x+c)%m
    return z


def anchor(q,base):
    t=monotonic()
    _,c=data(q)
    assert isprime(q) and q>=5
    P=fmpz_poly([1]*q)
    fold,orbit,mul,twist=base["operations"](q,1,block=128)
    A=fold(c)
    W=P.resultant(A)
    g=int(primitive_root(q))
    print("begin lower orbit adjugate",W.bit_length(),round(monotonic()-t,3),flush=True)
    B=twist(orbit(A,q-2,g),g)
    assert W>1 and mul(A,B)==fmpz_poly([W])
    H=W
    for coef in B:
        H=H.gcd(coef)
        if H==1:break
    print("lower adjugate content",H,round(monotonic()-t,3),flush=True)
    if H!=1:
        raise ArithmeticError("the actual lower packet has noncyclic support")
    T=(fmpz_poly([0,1])*B)%P
    C=fmpz_mod_ctx(W)
    for j in range(P.degree()):
        if B[j].gcd(W)==1:
            R=fmpz(int(C(T[j])/C(B[j])))
            break
    else:
        raise ArithmeticError("this verifier requires a unit coordinate")
    assert all((T[i]-R*B[i])%W==0 for i in range(P.degree()))
    assert evaluate(P,R,W)==evaluate(A,R,W)==0
    assert (R-1).gcd(W)==1
    print("anchor certified",q,j,R.bit_length(),"root mod 12791",R%12791,
          round(monotonic()-t,3),flush=True)
    return W,R


def phase_gcds(D,W,R,q):
    # Exact cyclic Bluestein transform. The output is scaled by unit
    # r^(−k²/2) in each row, irrelevant for the gcd.
    assert (R-1).gcd(W)==1
    powers=[fmpz(1)]
    for _ in range(q):
        powers.append(powers[-1]*R%W)
    assert powers.pop()==1
    assert all((x-1).gcd(W)==1 for x in powers[1:])
    tri=[(i*i*((q+1)//2))%q for i in range(q)]
    P=fmpz_poly([(D[i]*powers[tri[i]])%W for i in range(q)])
    Q=fmpz_poly([powers[(-j)%q] for j in tri])
    C=P*Q
    out=[W.gcd((C[k]+C[k+q])%W) for k in range(1,q)]
    for k in (1,(q-1)//2,q-1):
        z=(C[k]+C[k+q])*powers[tri[k]]%W
        assert z==evaluate(D,powers[k],W)
    return out


def main():
    p=ArgumentParser()
    p.add_argument("--q",type=int,default=113)
    p.add_argument("--base",type=Path,required=True)
    p.add_argument("--row",type=Path,help="fresh relative carry row from check_q113_modular_cross.py")
    a=p.parse_args()
    blob=a.base.read_bytes()
    assert sha1(b"blob "+str(len(blob)).encode()+b"\0"+blob).hexdigest()==(
        "fac88980c13c7dcf3abaef5249d571297b2c99bd")
    assert phase_gcds(fmpz_poly([-1775,1]),fmpz(3751),fmpz(202),5)==[121,31,1,1]
    W,R=anchor(a.q,run_path(str(a.base)))
    if a.row:
        D=fmpz_poly([fmpz(int(s,16)) for s in a.row.read_text().splitlines()])
        output=phase_gcds(D,W,R,a.q)
        print("phase gcds not equal to one:",[(i,g) for i,g in enumerate(output,1) if g!=1],
              flush=True)


if __name__=="__main__":
    main()
