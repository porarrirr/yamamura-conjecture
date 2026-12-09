"""Independent exact checks for the finite sieve and block obstruction."""
from math import isqrt
from sympy import Poly, symbols, primerange
X = symbols('X')

def residue(n,p):
    q=1; d=n
    while q*p<=n: q*=p
    while d%p==0: d//=p
    m=n//q
    H=Poly(sum(pow(j,-1,p)*X**j for j in range(1,m+1))+int(q==1),X,modulus=p)
    if d!=n and H.eval(1)%p==0: return 0
    J=H*Poly(X-1,X,modulus=p)
    u=Poly(1,X,modulus=p); v=Poly(X,X,modulus=p).rem(J); k=d
    while k:
        if k&1: u=(u*v).rem(J)
        v=(v*v).rem(J); k//=2
    B=(u-Poly(1,X,modulus=p)).exquo(Poly(X-1,X,modulus=p))
    if B.is_zero: return 0
    return int(H.resultant(B))*pow(int(H.LC())%p,d-1-B.degree(),p)%p

def dyadic(n):
    q=1<<(n.bit_length()-1); a=[0]*n
    a[0]=q%8
    for k in range(1,n+1):
        v=k&-k
        a[k%n]=(a[k%n]+(q//v)*pow(k//v,-1,8))%8
    M=[[(a[(i-j)%n]-a[(n-1-j)%n])%8 for j in range(n-1)] for i in range(n-1)]
    z=1
    for i in range(n-1):
        k=next(j for j in range(i,n-1) if M[j][i]%2)
        if k!=i: M[i],M[k]=M[k],M[i]; z=-z
        z=z*M[i][i]%8; v=pow(M[i][i],-1,8)
        for j in range(i+1,n-1):
            c=M[j][i]*v%8
            if c:
                for h in range(i+1,n-1): M[j][h]=(M[j][h]-c*M[i][h])%8
    return z%8

def main():
    for n in range(9,130,2):
        q=1<<(n.bit_length()-1)
        assert dyadic(n)==[3,7,1,5][4*(n-q)//q]
    print('61 dyadic direct determinant comparisons')
    for s,expected in [(941619,109),(943341,109),(1335437,127),(5499285,107),(7343723,107)]:
        n=s*s; q=1<<(n.bit_length()-1)
        assert 3*q<=2*n and 4*n<7*q
        vals=[(p,residue(n,p)) for p in primerange(3,expected+1)]
        witness=[p for p,r in vals if pow(r,(p-1)//2,p)==p-1]
        assert witness==[expected], (s,witness)
        print(s,n,'witness',expected,'residue',vals[-1][1],'singular',[p for p,r in vals if r==0])
    for a,bs in [(309,[195,133,110]),(2726,[1720,1174,971,788]),(7386,[4660,3181,2631,2135,1996,1807])]:
        q=1<<a; ps=list(primerange(3,18))[:len(bs)]
        assert all(7*q<=8*p**b and 2*p**b<=3*q for p,b in zip(ps,bs))
        lo=isqrt(3*q//2-1)+1; hi=isqrt(7*q//4-1)
        count=(hi+1)//2-lo//2
        assert count>0
        print('block',a,'maxprime',ps[-1],'odd roots digits',len(str(count)))

if __name__=='__main__': main()
