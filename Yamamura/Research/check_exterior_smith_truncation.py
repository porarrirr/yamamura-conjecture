import math, sys, itertools
import sympy as S
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
x=S.symbols('x')
def is_square(n): return math.isqrt(n)**2==n
def is_fourth(n): return is_square(n) and is_square(math.isqrt(n))
def merge_smith(xs):
    xs=list(xs)
    for i in range(1,len(xs)):
        for j in range(i,0,-1):
            a,b=xs[j-1],xs[j]; g=math.gcd(a,b)
            xs[j-1],xs[j]=g,a//g*b
    assert all(b%a==0 for a,b in zip(xs,xs[1:]))
    return xs

def odd_layer_integer(xs):
    xs=merge_smith(xs)
    top=math.prod(xs[::-2]); bot=math.prod(xs[-2::-2]); assert top%bot==0
    return top//bot

def tensor_index(a,b):return math.prod(math.gcd(i,j) for i in a for j in b)
def energy(blocks):
    k=len(blocks); Z=[[tensor_index(a,b) for b in blocks] for a in blocks]; H=math.prod(z for row in Z for z in row)
    L=1
    for bits in itertools.product((False,True),repeat=k):
        cut=math.prod(Z[i][j] for i in range(k) for j in range(k) if bits[i] and not bits[j]);L=math.lcm(L,cut)
    assert H%L**4==0
    return H//L**4

def exterior_orders(xs):
    xs=[a for a in xs if a>1]
    return [math.prod(math.gcd(*z) for z in itertools.combinations(xs,k)) for k in range(1,len(xs)+1)]

def check_exterior(xs):
    Q=odd_layer_integer(xs); up=down=1
    for r,A in enumerate(exterior_orders(xs),1):
        if r%2: up*=A**(2**(r-1))
        else: down*=A**(2**(r-1))
        num,den=(up,down*Q) if r%2 else (down*Q,up)
        assert num%den==0; t=num//den
        for _ in range(r):
            assert is_square(t);t=math.isqrt(t)
    assert up==down*Q

def check_truncated_binomial():
    for b in range(129):
        z=0
        for r in range(1,130):
            z+=(-2)**(r-1)*math.comb(b,r)
            err=(-1)**(r+1)*(z-b%2)
            assert err>=0 and err%(2**r)==0
    print('Truncated parity: 16641 exact comparisons PASS')

def actual(n):
    L=math.lcm(*range(1,n+1)); A=S.Poly(L+sum(L//k*x**k for k in range(1,n+1)),x,domain=ZZ); blocks=[]
    for d in S.divisors(n)[1:]:
        phi=S.Poly(S.cyclotomic_poly(d,x),x,domain=ZZ); k=phi.degree(); a=A%phi; cols=[]
        for _ in range(k):
            cols.append([int(a.nth(i)) for i in range(k)]);a=(a*S.Poly(x,x,domain=ZZ))%phi
        M=S.Matrix(k,k,lambda i,j:cols[j][i]); D=smith_normal_form(M,domain=ZZ)
        inv=[abs(int(D[i,i])) for i in range(k)];assert math.prod(inv)==abs(int(S.resultant(A,phi)));blocks.append(inv)
    xs=merge_smith(list(itertools.chain.from_iterable(blocks))); P=math.prod(xs);Q=odd_layer_integer(xs);E=energy(blocks)
    assert P%Q==0 and is_square(P//Q) and xs[-1]%Q==0
    assert E%Q==0 and is_fourth(E//Q)
    check_exterior(list(itertools.chain.from_iterable(blocks)))
    print(f'n={n}: P digits={len(str(P))}, Q digits={len(str(Q))}, E digits={len(str(E))}, Q square={is_square(Q)}, E/Q fourth={is_fourth(E//Q)}, E/Q={E//Q}')
    assert not is_square(Q)

def strict():
    p=199; s=21615; n=s*s; e=3; m=n//p**e; M=p*p
    assert m==59 and p<=n<p**(e+1) and n%p!=0
    k=n.bit_length()-1;assert 6*(1<<k)<=4*n<7*(1<<k)
    H=S.Poly(sum(pow(j,-1,p)*x**j for j in range(1,m+1)),x,modulus=p)
    z=S.Poly(x,x,modulus=p); t=S.Poly(1,x,modulus=p); a=n
    while a:
        if a&1:t=t*z%H
        z=z*z%H;a//=2
    g=S.gcd(H,t-1).monic();roots=[102,115,155,106]
    assert g==S.Poly(math.prod(x-r for r in roots),x,modulus=p).monic()
    assert [int(S.n_order(r,p)) for r in roots]==[99,99,99,3]
    residues=[]
    for a in roots:
        z=pow(a,p,M);assert pow(z,n,M)==1
        step=pow(z,p**(e-1),M); v=0;zz=1
        for i in range(1,n//p**(e-1)+1):
            zz=zz*step%M
            v=(v+zz*(pow(i//p,-1,M) if i%p==0 else p*pow(i,-1,M)))%M
        assert v%p==0 and v!=0; residues.append(v)
    assert residues==[19303,11343,9950,12338]
    # All remaining roots are nonsingular, hence the two nonzero profiles are (3),(1).
    assert energy([[p]*3,[p]])==p**4
    assert odd_layer_integer([p]*4)==1
    print(f'n={n}, p={p}: four singular split roots, residues={residues}; v_p(E)=4, v_p(Q)=0')
if __name__=='__main__':
    print(sys.version.split()[0],S.__version__)
    for n in (9,25): actual(n)
    strict()
    check_truncated_binomial()
