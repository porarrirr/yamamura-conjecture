# Python 3, SymPy 1.14.0; exact q=5 stationary-model certificate.
import sympy as s
from math import lcm
X,Y=s.symbols('X Y'); q=5; n=q*q; L=lcm(*range(1,n+1)); p=601; Q=5**8
phi=s.Poly(s.cyclotomic_poly(q,X),X,domain=s.QQ); psi=s.Poly(s.cyclotomic_poly(n,X),X,domain=s.QQ)
A=s.Poly(L+sum(L//j*X**j for j in range(1,n+1)),X,domain=s.QQ)
a=A.rem(phi); b=A.rem(psi)
c=s.Poly(s.resultant(X**q-Y,s.rem(A.as_expr(),X**q-Y,X),X).subs(Y,X),X,domain=s.QQ).rem(phi)
R=int(s.resultant(phi,A)); S=int(s.resultant(psi,A)); assert s.resultant(phi,c)==S
assert (R%p,S%p)==(475,474) and pow(R%p,300,p)==pow(S%p,300,p)==600
assert R%8==S%8==1

def red(f,m):
    f=s.Poly(f,X,domain=s.QQ).rem(phi)
    vals=[]
    for i in range(4):
        z=f.nth(i); num,den=map(int,z.as_numer_denom()); vals.append(num*pow(den,-1,m)%m)
    return s.Poly(sum(z*X**i for i,z in enumerate(vals)),X,domain=s.QQ)

def ev(f,z,m):
    return sum(int(f.nth(i))*pow(z,i,m) for i in range(4))%m

rho=(a*s.invert(c,phi)).rem(phi)
g=int(s.primitive_root(p)); z=pow(g,(p-1)//q,p); roots=[pow(z,2**i,p) for i in range(4)]
rr=[ev(red(rho,p),z,p) for z in roots]; rprod=1
for x in rr: rprod=rprod*x%p
vvals=[next(i for i in range(1,p) if i*i%p==rprod),1,1,1]; y=[rr[i]*pow(vvals[i]**2,-1,p)%p for i in range(4)]
wvals=[1]
for i in range(3): wvals.append(wvals[-1]*pow(y[i],-1,p)%p)
assert wvals[-1]*pow(wvals[0],-1,p)%p==y[-1]
vp=red(s.interpolate(list(zip(roots,vvals)),X),p); wp=red(s.interpolate(list(zip(roots,wvals)),X),p)
vq=s.Poly(1,X,domain=s.QQ)
for _ in range(8):
    vq=red((vq+(rho*s.invert(vq,phi)).rem(phi)).mul_ground(s.Rational(1,2)),Q)
assert red(vq*vq-rho,Q).is_zero

def crtpoly(f,h):
    return s.Poly(sum(int(s.ntheory.modular.crt([p,Q],[int(f.nth(i)),int(h.nth(i))])[0])*X**i for i in range(4)),X,domain=s.QQ)

v=crtpoly(vp,vq); w=crtpoly(wp,s.Poly(1,X,domain=s.QQ)); sw=s.Poly(w.as_expr().subs(X,X**2),X,domain=s.QQ).rem(phi)
a1=(c*v*v*w*s.invert(sw,phi)).rem(phi)
assert red(a1-a,p).is_zero and red(a1-a,Q).is_zero
D=lcm(*(int(a1.nth(i).as_numer_denom()[1]) for i in range(4))); assert s.gcd(D,p*Q)==1
t=D*pow(D,-1,p*Q); a1=a1.mul_ground(t*t); assert all(z.q==1 for z in a1.all_coeffs())
u=a1-a; h=(u-phi*(u.diff()*s.invert(phi.diff(),phi)).rem(phi)).rem(phi**2)
delta=(psi**2*(h*s.invert(psi**2,phi**2)).rem(phi**2)).rem(phi**2*psi**2)
B=A+delta
assert all(z.q==1 for z in B.all_coeffs())
assert B.rem(psi)==b and B.rem(phi)==a1 and B.diff().rem(phi*psi).is_zero
assert all(int(z)%p==0 for z in delta.all_coeffs())
assert all(int(z)%5==0 for z in delta.all_coeffs())
N1=int(s.resultant(phi,a1)); square_root=S*int(s.resultant(phi,v))*t**(q-1); assert N1*S==square_root**2
assert not s.integer_nthroot(R*S,2)[1]
print('PASS: q=5, p=601; actual R,S residues',R%p,S%p,'degree B',B.degree(),'upper exact, stationarity, coefficient mod 601 and 5, exact square product')
