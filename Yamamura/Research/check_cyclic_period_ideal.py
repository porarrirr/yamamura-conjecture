"""Exact same-place moment ideals for prime squares. Python + python-flint."""
import argparse
from collections import Counter
from math import lcm
from time import monotonic

from flint import fmpz, fmpz_mat, fmpz_poly
from sympy import isprime


class PeriodAlgebra:
    """Integral order with basis 1,G_0,...,G_(q-2), G_(q-1)=-sum other G_i."""

    def __init__(self, q):
        assert q >= 3 and isprime(q)
        self.q, self.n = q, q*q
        n = self.n
        self.H = H = sorted({pow(a, q, n) for a in range(1,q)})
        assert len(H) == q-1 and all(pow(x,q-1,n)==1 for x in H)
        self.type = kind = [None]*n
        kind[0] = -2
        for a in range(1,q):
            kind[a*q] = -1
        for i in range(q):
            u=1+i*q
            for h in H:
                k=u*h%n
                assert kind[k] is None
                kind[k]=i
        assert None not in kind
        self.rules=[]
        for d in range(q):
            c=Counter(kind[(1+(1+d*q)*h)%n] for h in H)
            self.rules.append(((q-1)*c.pop(-2,0)-c.pop(-1,0), tuple(c.items())))

    def element(self,a):
        q=self.q
        return [a[0]]+[a[j]-a[q] for j in range(1,q)]

    def multiply_period(self,v,j):
        q=self.q
        out=[fmpz(0) for _ in range(q+1)]
        out[j+1]=v[0]
        for i in range(q-1):
            a=v[i+1]
            c, terms=self.rules[(j-i)%q]
            if c: out[0]+=c*a
            for k,m in terms:
                out[(k+i)%q+1]+=a if m==1 else m*a
        return self.element(out)

    def matrix(self,a):
        # mat works by rows; transpose the column constructions
        q=self.q
        return fmpz_mat([a]+[self.multiply_period(a,i) for i in range(q-1)]).transpose()

    def moment(self, A, j):
        q,n=self.q,self.n
        v=[fmpz(0) for _ in range(q+1)]
        for i,a in enumerate(A):
            t=self.type[(i+j)%n]
            if t==-2: v[0]+=(q-1)*a
            elif t==-1: v[0]-=a
            else: v[t+1]+=a
        return self.element(v)

    def gram(self):
        q=self.q
        return fmpz_mat([[q]+[0]*(q-1)]+
                        [[0]+[(q-1)*q if i==j else -q for j in range(q-1)]
                         for i in range(q-1)])

    def ring_poly(self,v):
        """Independent evaluation coordinates in the full cyclotomic quotient."""
        q,n=self.q,self.n
        c=[0]*n
        c[0]=v[0]
        for i in range(q-1):
            for h in self.H:
                c[(1+i*q)*h%n]=v[i+1]
        return fmpz_poly(c)

    def cyclo(self):
        c=[0]*(self.q*(self.q-1)+1)
        for a in range(self.q): c[a*self.q]=1
        return fmpz_poly(c)


class OddPeriodAlgebra:
    """Degree 2q fixed field of the order (q-1)/2 subgroup for q=3 mod 4."""

    def __init__(self,q):
        assert isprime(q) and q%4==3
        self.dim, self.q, self.n=2*q,q,q*q
        n=self.n
        H=sorted({pow(a*a,q,n) for a in range(1,q)})
        self.H=H
        assert len(H)==(q-1)//2 and n-1 not in H
        self.type=kind=[None]*n
        kind[0]=0
        for a in range(2):
            sign=(-1)**a
            for h in H:
                kind[sign*q*h%n]=1+a
            for k in range(q):
                for h in H:
                    j=sign*(1+k*q)*h%n
                    assert kind[j] is None
                    kind[j]=3+a*q+k
        assert None not in kind
        self.reps=[q]+[(-1)**a*(1+j*q) for a in range(2) for j in range(q-1)]
        self.generator=2  # basis coordinate of G_(0,0)

    def element(self,a):
        q=self.q
        return [a[0]-a[2],a[1]-a[2]]+[a[3+i*q+j]-a[3+i*q+q-1]
                    for i in range(2) for j in range(q-1)]

    def matrix(self,v):
        q=self.q
        rows=[v]
        for k in self.reps:
            w=[fmpz(0)]*(3+2*q)
            w[self.type[k%self.n]]+=v[0]
            for i,a in zip(self.reps,v[1:]):
                if not a: continue
                for x,num in self.monomial(i,k).items():
                    w[x]+=a*num
            rows.append(self.element(w))
        return fmpz_mat(rows).transpose()

    def generator_matrix(self):
        n,q=self.n,self.q
        rows=[]
        for k in [0]+self.reps:
            w=[0]*(3+2*q)
            if k==0: w[3]=1
            else:
                for x,num in self.monomial(1,k).items(): w[x]=num
            rows.append(self.element(w))
        return fmpz_mat(rows).transpose()

    def monomial(self,r,t):
        c=Counter(self.type[(r+t*h)%self.n] for h in self.H)
        if 0 in c: c[0]*=len(self.H)
        return c

    def moment(self,A,j):
        v=[fmpz(0)]*(3+2*self.q)
        for i,a in enumerate(A):
            t=self.type[(i+j)%self.n]
            v[t]+=a*len(self.H) if t==0 else a
        return self.element(v)

    def ring_poly(self,v):
        c=[0]*self.n;c[0]=v[0]
        for i,a in zip(self.reps,v[1:]):
            for h in self.H: c[i*h%self.n]=a
        return fmpz_poly(c)

    def cyclo(self):
        c=[0]*(self.q*(self.q-1)+1)
        for i in range(self.q): c[i*self.q]=1
        return fmpz_poly(c)



class PowerNorm:
    """Use a small exact basis change before the large integer resultant."""

    def __init__(self, E):
        q=getattr(E,"dim",E.q)
        G=E.generator_matrix() if hasattr(E,"generator_matrix") else E.matrix([0,1]+[0]*(q-2))
        self.P=G.charpoly()
        a=fmpz_mat([[1]]+[[0]]*(q-1))
        cols=[]
        for _ in range(q):
            cols.append([a[i,0] for i in range(q)])
            a=G*a
        self.K=fmpz_mat(cols).transpose()
        self.q=q

    def norms(self, values):
        V=fmpz_mat(values).transpose()
        Cp=self.K.solve(V)
        out=[]
        for j in range(len(values)):
            c=[Cp[i,j] for i in range(self.q)]
            b=lcm(*(int(a.denominator) for a in c))
            z=fmpz_poly([int(a.numerator)*(b//int(a.denominator)) for a in c])
            d,r=divmod(abs(self.P.resultant(z)),b**self.q)
            assert r==0
            out.append(d)
        return out


def index(modulus, matrices):
    """abs(det HNF) of the column span, augmented by modulus times the basis."""
    assert modulus>0
    if modulus==1: return fmpz(1)
    q=matrices[0].nrows()
    rows=[[modulus if i==j else fmpz(0) for j in range(q)] for i in range(q)]
    for M in matrices:
        rows.extend([[M[j,i]%modulus for j in range(q)] for i in range(q)])
    h=fmpz_mat(rows).hnf()
    ans=fmpz(1)
    for i in range(q): ans*=abs(h[i,i])
    assert ans>0
    return ans



def exact(q, max_moments=3, odd=False):
    st=monotonic()
    E=OddPeriodAlgebra(q) if odd else PeriodAlgebra(q)
    label="odd" if odd else "max"
    n=q*q
    L=fmpz(lcm(*range(1,n+1)))
    A=[L]+[L//i for i in range(1,n+1)]
    method=PowerNorm(E)
    values=[E.moment(A,j) for j in range(min(len(E.H),max_moments))]
    # Compute first two norms together; usually no other moment is required.
    norms=method.norms(values[:2])
    B0=norms[0]
    assert B0>0
    norm_gcd=B0
    kept=[values[0]]
    ideal=B0
    for j in range(1,len(values)):
        D=norms[j] if j<len(norms) else method.norms([values[j]])[0]
        if not D: continue
        norm_gcd=norm_gcd.gcd(D)
        kept.append(values[j])
        # HNF is unnecessary when gcd=1. Otherwise form small matrices mod gcd.
        ideal=index(norm_gcd,[E.matrix([x%norm_gcd for x in z]) for z in kept]) if norm_gcd!=1 else fmpz(1)
        print(f'q={q} sector={label} moments={j+1} first bits={int(B0).bit_length()} second bits={int(D).bit_length()} '
              f'gcd={int(norm_gcd) if norm_gcd<10**100 else int(norm_gcd).bit_length()} '
              f'index={int(ideal) if ideal<10**100 else int(ideal).bit_length()} '
              f'elapsed={monotonic()-st:.3f}',flush=True)
        if ideal==1: break
    known={(11,False):27,(47,False):67,(59,False):2809,(83,False):1,
           (23,True):1,(47,True):1,(59,True):20396149,(83,True):1}
    if max_moments>=2 and (q,odd) in known:
        assert norm_gcd==known[q,odd] and ideal==1
    return norm_gcd,ideal


def lower_odd(q,max_moments=3):
    assert isprime(q) and q%4==3
    n=q*q
    L=fmpz(lcm(*range(1,n+1)))
    A=[fmpz(0) for _ in range(q)]; A[0]=L
    for i in range(1,n+1): A[i%q]+=L//i
    squares={a*a%q for a in range(1,q)}
    k=(q+1)//4
    f=(q-1)//2
    mats=[]
    d=fmpz(0)
    ans=None
    for j in range(min(max_moments,f)):
        b=fmpz(0);a=fmpz(0)
        for i,c in enumerate(A):
            v=(i+j)%q
            if not v: a+=f*c
            elif v in squares: b+=c
            else: a-=c;b-=c
        M=fmpz_mat([[a,-k*b],[b,a-b]])
        D=abs(M.det())
        assert D>0
        d=d.gcd(D)
        mats.append(M)
        ans=d if j==0 else index(d,mats)
        if ans==1: break
    print(f"q={q} lower H_(q-1)/2 ideal index={ans} rational norm gcd={d}",flush=True)
    return ans


def check_small():
    nprod=ntrace=nctrl=0
    # Product/trace formulas compared independently modulo the full Phi_(q^2).
    for q in (3,5,7,11,13,17,19):
        E=PeriodAlgebra(q)
        n=q*q
        C=E.cyclo()
        assert E.gram().det()==q**(2*q-2)
        for i in range(q-1):
            for j in range(q-1):
                a=[0]*q; a[i+1]=1
                b=[0]*q; b[j+1]=1
                x=E.ring_poly(a);y=E.ring_poly(b)
                assert (x*y-E.ring_poly(E.multiply_period(a,j)))%C==0
                prod=(x*y)%C
                tt=fmpz_poly([0])
                for k in range(q):
                    samples=[0]*n
                    for t,c in enumerate(prod.coeffs()): samples[t*(1+q*k)%n]+=c
                    tt+=fmpz_poly(samples)%C
                assert tt% C==fmpz_poly([E.gram()[i+1,j+1]])
                nprod+=1
        for u in range(q):
            c=[(t*t+17*u*t+u)%35-17 for t in range(n+1)]
            for j in range(3):
                aa=[0]*n
                for h in E.H:
                    for t,v in enumerate(c): aa[(t+j)*h%n]+=v
                assert (E.ring_poly(E.moment(c,j))-fmpz_poly(aa))%C==0
                ntrace+=1

    for q in (5,7,11,13,17,19,23):
        E=PeriodAlgebra(q)
        method=PowerNorm(E)
        L=fmpz(lcm(*range(1,q*q+1)))
        A=[L]+[L//i for i in range(1,q*q+1)]
        values=[E.moment(A,j) for j in range(min(q-1,5))]
        assert method.norms(values)==[abs(E.matrix(a).det()) for a in values]

    for q in (7,11,19,23):
        E=OddPeriodAlgebra(q)
        method=PowerNorm(E)
        C=E.cyclo()
        L=fmpz(lcm(*range(1,q*q+1)))
        A=[L]+[L//i for i in range(1,q*q+1)]
        values=[E.moment(A,j) for j in range(3)]
        assert method.norms(values)==[abs(E.matrix(a).det()) for a in values]
        G=E.ring_poly([0,0,1]+[0]*(2*q-3))
        for row in range(2*q):
            v=[0]*(2*q)
            v[row]=1
            assert (G*E.ring_poly(v)-E.ring_poly([E.generator_matrix()[j,row]
                    for j in range(2*q)]))%C==0
        for j,B in enumerate(values):
            lit=[0]*(q*q)
            for r,a in enumerate(A):
                for h in E.H: lit[(r+j)*h%(q*q)]+=a
            assert (E.ring_poly(B)-fmpz_poly(lit))%C==0

    # Same-place vs rational norm: in a split finite-field fiber, take the
    # idempotent supported at one place and its complement. Their norms both
    # vanish, but the ideal is the unit ideal. Recover the idempotent using
    # literal period evaluations, not the multiplication tensor.
    for q,p in ((3,19),(5,101),(7,197),(11,727)):
        E=PeriodAlgebra(q)
        n=q*q
        assert isprime(p) and (p-1)%n==0
        z=next(k for k in range(2,p) if pow(k,n,p)==1 and pow(k,q,p)!=1)
        vals=[sum(pow(z,(1+i*q)*h%n,p) for h in E.H)%p for i in range(q)]
        M=fmpz_mat([[1]+[vals[(i+j)%q] for j in range(q-1)] for i in range(q)])
        M_inv = M.inv()
        assert int(M.det())%p
        for j in range(q):
            A=[int(M_inv[i,j].numerator)*pow(int(M_inv[i,j].denominator),-1,p)%p for i in range(q)]
            B=[-a%p for a in A];B[0]=(B[0]+1)%p
            U,V=E.matrix(A),E.matrix(B)
            assert int(U.det())%p==int(V.det())%p==0
            assert index(fmpz(p),[U,V])==1
            assert index(fmpz(p),[U,U])==p**(q-1)
            nctrl+=1
    print("products and traces",nprod,"literal moments",ntrace,"same-place controls",nctrl)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('q',nargs='*',type=int)
    parser.add_argument('--lower',action='store_true')
    parser.add_argument('--odd',action='store_true')
    parser.add_argument('--moments',type=int,default=3)
    args=parser.parse_args()
    if not args.q: check_small()
    else:
        for q in args.q:
            if args.lower: lower_odd(q,args.moments)
            else: exact(q,args.moments,args.odd)


if __name__=='__main__': main()
