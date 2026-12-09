from math import lcm, isqrt
import sys

def primes_to(y):
    a = bytearray(b'\1') * (y+1)
    a[:2] = b'\0\0'
    for p in range(2,isqrt(y)+1):
        if a[p]:
            a[p*p::p] = b'\0' * ((y-p*p)//p+1)
    return [p for p in range(3,y+1) if a[p]]

def mulmod(a,b,h,p):
    d=len(h)-1
    c=[0]*(2*d-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    for i in range(len(c)-1,d-1,-1):
        for j in range(d):
            c[i-d+j]=(c[i-d+j]-c[i]*h[j])%p
    return c[:d]

def xpow(n,h,p):
    d=len(h)-1
    x=[0,1]+[0]*(d-2)
    a=[1]+[0]*(d-1)
    for b in bin(n)[2:]:
        a=mulmod(a,a,h,p)
        if b=='1': a=mulmod(a,x,h,p)
    return a

def check(z):
    y=z**3
    ps=primes_to(y)
    M=lcm(8,y,*[p*(p-1) for p in ps])
    for p in ps:
        if p>z: break
        for j in range(2,p-1): M=lcm(M,p**j-1)
    t=(16*M-1).bit_length()
    Q=1<<(2*t)
    L=isqrt(3*Q//2-1)+1
    s=1+M*((L-1+M-1)//M)
    n=s*s
    assert 3*Q<=2*n and 4*n<7*Q and s<43*M and s%2==1
    assert n.bit_length()<=20*y and s>6001
    count=0
    for p in ps:
        assert n%p==1 and n%(p-1)==1
        if p>=5: assert 3*(pow(2,n,p)+1)%p==9%p
        if p>z: continue
        for m in range(1,p):
            # Monic (X-1) H_m; check X^n-X is zero in its quotient.
            H=[0]+[m*pow(i,-1,p)%p for i in range(1,m+1)]
            h=[(-H[0])%p]+[(H[i-1]-H[i])%p for i in range(1,len(H))]+[H[-1]]
            assert xpow(n,h,p)==[0,1]+[0]*(len(h)-3)
            count+=1
    print(f'z={z} Y={y} n_bits={n.bit_length()} primes={len(ps)} band_controls={count}')

if __name__=='__main__':
    for z in map(int,sys.argv[1:] or [5,7,11,13]):
        assert z>=5
        check(z)
