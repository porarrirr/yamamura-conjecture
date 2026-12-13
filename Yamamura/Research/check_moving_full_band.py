"""Independent finite-field norm ratios for the moving full digit."""
from math import isqrt
from flint import nmod_poly

def prime(m):
    return m >= 2 and all(m % d for d in range(2, isqrt(m)+1))

q,p,a=58490881,1279,4
n=q*q
M=1<<(n.bit_length()-1)
assert prime(p) and prime(q)
assert 6*M<4*n<7*M and (p-1)*p**a<=n<p**(a+1)
assert q%2048==1 and pow(q%p,(p-1)//2,p)==p-1
x=nmod_poly([0,1],p)
H=nmod_poly([(-pow(j,-1,p))%p for j in range(1,p)],p)
assert H.degree()==p-2 and H[p-2]==1
D=[int(H.resultant((x.pow_mod(q**i,H*(x-1))-1)/(x-1))) for i in range(3)]
assert all(D)
r,s=[D[j]*pow(D[j-1],-1,p)%p for j in (1,2)]
assert [pow(c,(p-1)//2,p) for c in (r,s)]==[p-1,p-1]
print("q, p, a:",q,p,a,"exact resultant ratios mod p:",r,s)
print("both layer symbols −1; product +1")
