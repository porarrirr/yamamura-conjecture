"""Four distinct least odd witness primes among actual #634 survivor classes."""
from math import gcd, lcm
from flint import fmpz, nmod_poly

S = 240357480977733541556286116101042456235981681325764126171156296281111549120084124002034606994062769
BANDS = ((5,281,2,4),(7,232,5,2400),(11,188,9,1771560),
         (13,176,5,28560),(17,159,13,24137568),(19,153,12,137160*19),
         (23,144,4,12166),(29,134,6,731640),
         (31,131,24,667109665779568676458084317636480),(37,125,5,1874160))
ROOTS = ((S+5492,17,79328720671200),(S+564,19,10074747525242400),
         (S+8*18305816253365440800,23,18305816253365440800),
         (S+962,37,436470684634636564159499931846016312701216940654492800))


def det(A,p):
    A = [r[:] for r in A]
    d = 1
    for j in range(len(A)):
        i = next((i for i in range(j,len(A)) if A[i][j]), None)
        if i is None:
            return 0
        if i != j:
            A[i],A[j] = A[j],A[i]
            d = -d
        v = A[j][j]
        d = d*v%p
        for i in range(j+1,len(A)):
            c = A[i][j]*pow(v,-1,p)%p
            for k in range(j+1,len(A)):
                A[i][k] = (A[i][k]-c*A[j][k])%p
    return d%p


def binary_geometric(n,x,Q):
    # Do not reduce the exponent and do not divide by x-1 in this replay.
    z, g = (x**0)%Q, (0*x)%Q
    for bit in bin(n)[2:]:
        g, z = ((1+z)*g)%Q, (z*z)%Q
        if bit == '1':
            g, z = (g+z)%Q, (x*z)%Q
    return g


def main():
    lo=max([3*2**652]+[b*p**e for p,e,b,T in BANDS])
    hi=min([7*2**651]+[(b+1)*p**e for p,e,b,T in BANDS])
    assert hi-lo>2
    # Integer interval with strict room on both sides, same for all four classes.
    I=(lo+(hi-lo)//3, lo+2*(hi-lo)//3)
    assert lo<I[0]<I[1]<hi
    for s, last, M in ROOTS:
        n=s*s
        assert lo<n<hi and s%2 and n.bit_length()-1==653
        assert len(str(s))==99 and fmpz(s).is_prime() and gcd(s,M)==1
        common=2
        output=[]
        for p,e,b,T in BANDS:
            if p>last:
                break
            common=lcm(common,p,T)
            assert n//p**e==b and n%p and gcd(s,T)==1 and T%(p-1)==0
            x=nmod_poly([0,1],p)
            Q=nmod_poly([b*pow(i,-1,p)%p for i in range(1,b+1)],p)
            assert x.pow_mod(T,Q).is_one()
            h, inv, _=(x-1).xgcd(Q)
            assert h.is_one()
            A=((x.pow_mod(n%T,Q)-1)*inv)%Q
            d=int(Q.resultant(A))
            z=binary_geometric(n,x,Q)
            assert A==z
            cols=[]
            for _ in range(Q.degree()):
                cols.append([int(z[i]) for i in range(Q.degree())])
                z=z*x%Q
            assert d==det(list(map(list,zip(*cols))),p)
            assert d and pow(d,(p-1)//2,p)==(p-1 if p==last else 1)
            output.append((p,n%T,d))
        assert common==M
        print("least odd witness",last,"root residue",s%M,"modulus",M,
              "prime, reduced exponent, normalized unit:",output)


if __name__=="__main__":
    main()
