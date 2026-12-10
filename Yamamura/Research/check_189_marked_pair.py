"""The same actual marked, fully split 189 pair has both angular outcomes."""
from flint import nmod_poly
from sympy import isprime
from check_189_above_degree import PHI, label_and_beta

p=379
p2=p*p
m=68
roots=(369,301)
d=189
X=nmod_poly([0,1],p)
H=nmod_poly([pow(j,-1,p) for j in range(1,m+1)],p)
S=(X-roots[0])*(X-roots[1])

def inv(a,f):
    g,b,_=a.xgcd(f)
    assert g==1
    return b%f

def complementary(n):
    h=H*pow(int(H.leading_coefficient()),-1,p)
    h0,rem=divmod(h,S)
    assert rem==0 and h0.gcd(S)==1
    v=pow(X,n,h0*(X-1))-1
    q,rem=divmod(v,X-1)
    assert rem==0
    q0=q*inv(S,h0)%h0
    q1=n%p*inv(X*(X-1)*S.derivative()%S,S)
    return int(h0.resultant(q0))*int(S.resultant(q1))%p

def lift(x,e,r):
    z=pow(x,p,p2)
    assert pow(z,d,p2)==1
    t=pow(z,pow(p,e-1,d),p2)
    w=[pow(t,i,p2) for i in range(d)]
    s=0
    for k in range(1,m*p+r+1):
        c=pow(k//p,-1,p2) if k%p==0 else p*pow(k,-1,p)
        s+=c*w[k%d]
    assert s%p==0
    return (s//p)%p

def check(a,b,e,r,want_vals,want_c,want_u,sg):
    n=3**(2*a)*7**(2*b)
    M=1<<(n.bit_length()-1)
    assert 6*M < 4*n < 7*M and n%p and e>=2
    assert n//p**e==m and n//p**(e-1)==m*p+r
    g=(pow(X,n,H)-1).gcd(H)
    if g(1)==0:
        g//=X-1
    assert g==S and S.gcd(nmod_poly(PHI,p))==S
    vals=[lift(z,e,r) for z in roots]
    assert vals==want_vals and all(vals)
    c=complementary(n)
    u=c*vals[0]*vals[1]%p
    assert c==want_c and u==want_u and pow(u,(p-1)//2,p)==sg
    print("actual marked split pair",a,b,e,r,vals,c,u,sg,flush=True)

if __name__=="__main__":
    assert isprime(p) and p%189==1
    for z in roots:
        assert pow(z,d,p)==1 and all(pow(z,d//q,p)!=1 for q in (3,7))
    assert [label_and_beta(z,p) for z in roots]==[(281,247,378),(83,100,1)]
    check(20,121,86,184,[47,106],210,180,1)
    check(20,2,8,215,[144,218],18,346,378)
