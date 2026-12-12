from flint import fmpz

def absolute_prime_jet(q, A, J, trace=False):
    """Multiplication determinant on Z[X]/Phi_q, first-order Bareiss."""
    k=q-1
    def circ(poly):
        c=[fmpz(0)]*q
        for j,x in enumerate(poly.coeffs()): c[j%q]+=x
        return [[c[(i-j)%q]-c[(k-j)%q] for j in range(k)] for i in range(k)]
    return determinant_jet(circ(A),circ(J),trace)


def determinant_jet(M,T,trace=False):
    k=len(M)
    d=fmpz(1); dt=fmpz(0); sg=1
    for s in range(k-1):
        if not M[s][s]:
            pivot=next((i for i in range(s+1,k) if M[i][s]),None)
            if pivot is None:
                raise ArithmeticError("no nonzero constant pivot at this value; use a shifted path")
            M[s],M[pivot]=M[pivot],M[s]
            T[s],T[pivot]=T[pivot],T[s]
            sg=-sg
        a,at=M[s][s],T[s][s]
        for i in range(s+1,k):
            b,bt=M[i][s],T[i][s]
            for j in range(s+1,k):
                c,ct=M[s][j],T[s][j]
                m0,m1=M[i][j],T[i][j]
                v,r=divmod(a*m0-b*c,d)
                assert not r
                g,r=divmod(a*m1+at*m0-b*ct-bt*c-dt*v,d)
                assert not r
                M[i][j],T[i][j]=v,g
            M[i][s]=T[i][s]=fmpz(0)
        M[s]=T[s]=None
        d,dt=a,at
        if trace: print("pivot",s,a.bit_length(),flush=True)
    return sg*M[-1][-1],sg*T[-1][-1]


def real_prime_jet(q,A,J,trace=False):
    """Pair conjugate contacts, then take a determinant in the real half-degree quotient."""
    from flint import fmpz_poly as Z
    def fold(a):
        c=[fmpz(0)]*q
        for i,x in enumerate(a): c[i%q]+=x
        return c
    a=fold(A); j=fold(J)
    both=fold(Z(a)*Z([a[-i%q] for i in range(q)]))
    diff=fold(Z(j)*Z([a[-i%q] for i in range(q)]))
    bothj=[diff[i]+diff[-i%q] for i in range(q)]
    assert all(both[i]==both[-i%q] for i in range(q))
    k=(q-1)//2
    S=[Z([2]),Z([0,1])]
    for i in range(2,k+1): S.append(S[-1].left_shift(1)-S[-2])
    P=1+sum(S[1:],Z([0]))
    assert P.degree()==k and P[k]==1
    def real(c):
        return (Z([c[0]])+sum((c[i]*S[i] for i in range(1,k+1)),Z([0])))%P
    def matrix(f):
        cols=[f.left_shift(j)%P for j in range(k)]
        return [[x[i] for x in cols] for i in range(k)]
    return determinant_jet(matrix(real(both)),matrix(real(bothj)),trace)

if __name__ == "__main__":
    from argparse import ArgumentParser
    from pathlib import Path
    from random import Random
    from time import monotonic
    import resource
    from flint import fmpz_poly
    from check_packet_collision_ledger import helper
    p=ArgumentParser(__doc__)
    p.add_argument("tensor_helper",type=Path)
    p.add_argument("--relative",type=Path)
    p.add_argument("--degree",type=int,default=231**2)
    p.add_argument("--conductor",type=int)
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    mod=helper(args.tensor_helper)
    r=Random(3)
    for q in (3,5,7,11,13,17,19,23):
        for _ in range(10):
            v=tuple(fmpz_poly([r.randrange(-126,127) for _ in range(2*q)]) for _ in range(2))
            assert real_prime_jet(q,*v)==mod.norm(q,v),q
    print("80 exact terminal norm/jet comparisons",flush=True)
    if args.relative:
        from sympy import isprime
        q,v=mod.read_record(args.relative)
        assert isprime(q) and q>2 and len(v)==2
        assert args.conductor and args.degree%args.conductor==0 and args.conductor%q==0
        t=monotonic()
        val=real_prime_jet(q,*v,trace=True)
        assert mod.modular_packet_controls(args.degree,args.conductor,val)>=2
        print("absolute norm, jet",[(x.bit_length(),mod.digest(x)) for x in val],
              "seconds",round(monotonic()-t,3),"max RSS KiB",
              resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        if args.output:
            mod.write_record(args.output,args.conductor,tuple(fmpz_poly([x]) for x in val))
