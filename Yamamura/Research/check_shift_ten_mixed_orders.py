from math import isqrt, gcd
from sympy import primerange, factorint, jacobi_symbol, legendre_symbol, divisors, mobius, n_order, sqrt_mod, isprime
A=341

def f(d):
    assert gcd(d,10)==1
    return int(d%10 in (3,9))

def raw_sign(r):
    fs=factorint(r); m=len(fs)
    sf=all(a==1 for a in fs.values())
    if m==1:
        q,a=next(iter(fs.items())); x=f(q**a)+f(q**(a-1))
    elif m==2:
        x=int(all(q%10 in (3,7) for q in fs))
    else:x=0
    return (-1)**(x+sf)

def correction(r):
    fs=factorint(r); P=max(fs); m=r//P**fs[P]
    return P if int(n_order(-2%P,P))==m else 1

def B(r):
    a=b=1
    for d in divisors(r):
        mu=int(mobius(r//d))
        if mu==1:a*=2**d+1
        if mu==-1:b*=2**d+1
    assert a%b==0
    return a//b

def hard(n):
    Q=1<<(n.bit_length()-1)
    return 3*Q<=2*n and 4*n<7*Q

def find_examples(Pmax=100000,E=4):
    out=[]; npr=0; eligible=0; valid=0
    for p in primerange(5,Pmax+1):
        npr+=1
        if legendre_symbol(-A,p)!=-1:continue
        r=int(n_order(-2%p,p))
        if r<=1 or gcd(r,10)!=1:continue
        fs=factorint(r)
        if len(fs)!=2 or all(a==1 for a in fs.values()) or not all(q%10 in (3,7) for q in fs):continue
        if correction(r)!=1:continue
        roots=sqrt_mod(10,r,all_roots=True)
        if not roots:continue
        eligible+=1
        for e in range(1,E+1):
            P=p**e; lo=isqrt(2*P-1)+1;hi=isqrt(3*P-1)
            for t in roots:
                s=lo+(t-lo)%r
                if s%2==0:s+=r
                for j in range(8):
                    u=s+2*r*j
                    if u>hi:break
                    n=u*u
                    assert n%r==10%r and 2*P<=n<3*P
                    assert (pow(2,n,p)+1)*pow(3,-1,p)%p==(-A)%p
                    valid+=1
                    if hard(n):out.append((n,u,p,r,e))
    return npr,eligible,valid,sorted(set(out))

if __name__=='__main__':
    count=0;cor=[]
    for r in range(3,2002,2):
        if gcd(r,10)!=1:continue
        v=B(r); sign=int(jacobi_symbol(-A,v));assert sign==raw_sign(r),(r,sign,raw_sign(r))
        c=correction(r);assert v%c==0 and (c==1 or v%c**2!=0)
        assert jacobi_symbol(-A,v//c)==sign*jacobi_symbol(-A,c)
        if c!=1 and sign==-1 and jacobi_symbol(-A,c)==-1:cor.append(r)
        count+=1
    for d in (1,3,7,9):assert jacobi_symbol((2**d+1)//3,A)==(-1)**f(d)
    r=13203
    assert raw_sign(r)==-1 and correction(r)==163
    assert n_order(-2%163,163)==81 and legendre_symbol(-A,163)==-1
    assert sqrt_mod(10,r,all_roots=True)
    n=629**2
    assert hard(n) and isprime(14653) and factorint(n-10)=={3:3,14653:1}
    for r in (9*14653,27*14653):
        assert raw_sign(r)==-1 and correction(r)==1 and 2*r+1>n//2
    npr,eligible,valid,out=find_examples()
    assert (npr,eligible,valid,len(out))==(9590,13,871,103)
    assert (1625621761,40319,23977,999,2) in out
    print('raw/primitive comparisons',count,'correction cancels',cor[:20],len(cor))
    print('scan primes, eligible, verified sampled roots, hard-quarter roots',npr,eligible,valid,len(out))
    print('smallest hard-quarter examples',out[:15])
