from math import gcd

# Polynomials are low-to-high coefficient lists over F_p.
def trim(a):
    while a and not a[-1]: a.pop()
    return a

def rem(a,b,p):
    a=trim(a[:]); b=trim(b[:]); inv=pow(b[-1],-1,p)
    while a and len(a)>=len(b):
        k=len(a)-len(b); c=a[-1]*inv%p
        for i,v in enumerate(b): a[i+k]=(a[i+k]-c*v)%p
        trim(a)
    return a

def pgcd(a,b,p):
    while b: a,b=b,rem(a,b,p)
    return [x*pow(a[-1],-1,p)%p for x in a]

def certificate(m,p,h):
    assert p**h<=m<p**(h+1) and gcd(m,p)==1
    P=p**(h+4); z=pow(3,p**(h+3),P)
    assert pow(z,m,P)==1 and z%p==3
    B=W=0
    for j in range(1,m+1):
        k=j; v=0
        while k%p==0: k//=p; v+=1
        c=p**(h-v)*pow(k,-1,P)%P
        B=(B+c*pow(z,j,P))%P; W=(W+c)%P
    S=sum(pow(z,j,P)*pow(j,-1,P) for j in range(1,m*p+1) if j%p)%P
    C=(B+p**(h+1)*S)%P
    H=[0]+[pow(j,-1,p) for j in range(1,m//p**h+1)]
    G=[1]*m
    assert pgcd(G,H,p)==[p-3,1]
    assert W%p**(h+2)!=0
    deriv=m*pow(1-3,-1,p)*sum(pow(3,r,p)*pow(r,-1,p) for r in range(1,p))%p
    print(m,p,h,z,B,W,S,C,deriv)
    return B,W,C,deriv

B,W,C,D=certificate(85,11,1)
assert B%11**3==0 and B//11**3%11==4
assert C%11**3==0 and C//11**3%11==2
assert (C+11**3)//11**3%11==3
B,W,C,D=certificate(475,11,2)
assert B%11**4==0 and B//11**4%11==6
assert C%11**5==0 and C//11**5%11==2 and D!=0
assert (C+11**5)//11**5%11==3
print('both certificates passed')
