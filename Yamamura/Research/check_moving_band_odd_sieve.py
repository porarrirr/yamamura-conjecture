"""Exact synchronized Band-2 odd-valuation replay; Python 3.12, SymPy 1.14."""
import argparse
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, lcm, prod
from sympy import factorint, ntheory, primerange


def up_root(n):
    r=isqrt(n)
    return r+(r*r<n)


def up_div(n,d):
    return -(-n//d)


def lattice_count(lo,hi,a,h):
    return max(0,(hi-1-a)//h-(lo-1-a)//h)


def bad_digits(p,depth_one=False):
    assert p>3 and p%8==3
    modulus=p*p
    r=p-2
    R=pow(-2,p,modulus)
    c=(R+R*R*pow(2,-1,modulus))%modulus
    assert c%p==0 and pow(R,p,modulus)==R
    L=0; t=0; w=1
    table=[]
    for j in range(1,p):
        w=w*r%p
        L=(L+w*pow(j,-1,p))%p
        table.append(L)
    vals=[(c//p-L+int(depth_one)+4*T)%p for T in [0]+table]
    return vals


def finite_gap_bound(L):
    if L<1:
        return 0
    h=isqrt(isqrt(L))
    while (h+1)**3<=L:
        h+=1
    return (L-1)//h+1+h*(h-1)//2


def step_row(n,p,e):
    return n//(p**(e-1))-2*p


def dense(p,e,n):
    modulus=p*p; p_to_e=p**e
    R=pow(-2,p,modulus)
    assert p_to_e*2<=n<3*p_to_e and n%p and pow(R,n,modulus)==1
    S=p_to_e%modulus
    power=1
    for j in range(1,n+1):
        power=power*R%modulus
        z,w=j,p_to_e
        while z%p==0:
            z//=p
            w//=p
        S=(S+w*pow(z,-1,modulus)*power)%modulus
    S%=modulus
    assert S%p==0
    return S//p


def small_controls():
    dense_count=gap_count=0
    for p in primerange(5,300):
        if p%8!=3:
            continue
        r=p-2
        for mode in (False,True):
            vals=bad_digits(p,mode)
            for h in range(1,p):
                count=sum(vals[i]==vals[i+h] for i in range(p-h))
                assert count<=h-1
                gap_count+=1
            for L in (2,3,5,12,29,60,p):
                if L>p:
                    continue
                for j in range(0,p-L+1):
                    assert max(Counter(vals[j:j+L]).values())<=finite_gap_bound(L)
                    gap_count+=1
        for e in range(1,5):
            lo,hi=up_root(2*p**e),up_root(3*p**e)
            d=int(ntheory.n_order(r,p))
            rho=int(prod(q**((v+1)//2) for q,v in factorint(d).items()))
            if 3*p**e>150000:
                continue
            for s in range((up_div(lo,rho)|1)*rho,hi,2*rho):
                n=s*s
                if n%p==0:
                    continue
                assert dense(p,e,n)==bad_digits(p,e==1)[step_row(n,p,e)]
                dense_count+=1
    print("short-gap and distribution controls",gap_count,"dense lifts",dense_count)


def floor_nth(n,e):
    lo,hi=0,1<<up_div(n.bit_length(),e)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**e<=n:
            lo=m
        else:
            hi=m
    return lo


def candidate_primes(K,e):
    N=1<<K
    low=floor_nth(3*N//5,e)
    high=floor_nth(7*N//10,e)
    return [p for p in primerange(low,high+1)
            if p>3 and p%8==3 and 3*N<=5*p**e and 10*p**e<=7*N]


@lru_cache(maxsize=512)
def prime_data(p):
    d=int(ntheory.n_order(p-2,p))
    rho=int(prod(q**((v+1)//2) for q,v in factorint(d).items()))
    assert (p-1)%d==0 and d%2 and rho<=p-1 and rho*rho%d==0
    return rho,[m for m,u in enumerate(bad_digits(p)) if u==0]


def panel(K,e,cap=7):
    primes=candidate_primes(K,e)
    if len(primes)<2 or max(primes)>150000:
        return None
    primes=sorted(primes,key=lambda p:(prime_data(p)[0],p))[:cap]
    N=1<<K
    lo=up_root(3*N//2); hi=up_root(7*N//4)
    step=2*lcm(*(prime_data(p)[0] for p in primes))
    a=step//2
    total=lattice_count(lo,hi,a,step)
    if not total:
        return None
    loss=0; modes=[]; forbidden=[]
    for p in primes:
        rho,B=prime_data(p)
        assert gcd(p,step)==1
        assert 2*p**e<=lo**2 and (hi-1)**2<3*p**e
        period=step*p
        offset=a+step*((-a*pow(step,-1,p))%p)
        ramified=lattice_count(lo,hi,offset,period)
        loss+=ramified
        row=0
        power=p**(e-1)
        for m in B:
            L=max(lo,up_root((2*p+m)*power))
            H=min(hi,up_root((2*p+m+1)*power))
            if H>L:
                forbidden.append((L,H))
                row+=lattice_count(L,H,a,step)
        loss+=row
        modes.append((p,rho,len(B),ramified,row))
    if loss>=total:
        return None
    for i in range(min(total,300)):
        s=a+step*(up_div(lo-a,step)+i)
        if s>=hi:
            break
        if any(L<=s<H for L,H in forbidden) or any(s%p==0 for p in primes):
            continue
        n=s*s
        vals=[]
        for p in primes:
            m=step_row(n,p,e)
            U=bad_digits(p)[m]
            assert U and pow(-2,n,p)==1
            vals.append((p,m,U,1-e*(n-1)))
        return (K,e,a,total,loss,s,modes,vals)
    return None


def check_panel():
    ans=panel(493,30,12)
    assert ans is not None
    K,e,D,total,loss,s,modes,vals=ans
    assert total==2622508718063916438163021562
    assert loss==659272893337263845963537
    assert total-loss==2621849445170579174317058025
    assert len(vals)==12 and D==2991935757085214415293684590746186134688743025
    assert s==195857208665606465951932438564761240733323882809025756814199338720770616425
    assert [u for p,m,u,v in vals]==[80232,33505,71242,66852,58753,1455,59504,871,82027,8669,75358,38049]
    n=s*s
    for p,m,u,v in vals:
        assert all(p%a for a in range(2,isqrt(p)+1))
        modulus=p*p
        r=p-2
        R=r*(1-(pow(r,n,modulus)-1)*pow(n,-1,modulus))%modulus
        assert pow(R,n,modulus)==1
        val=0
        # Independently evaluate the reindexed polynomial at the Newton lift
        # without splitting the two complete blocks or forming a prefix table.
        for j in range(2*p+m,0,-1):
            weight=pow(j//p,-1,modulus) if j%p==0 else p*pow(j,-1,modulus)
            val=((val+weight)*R)%modulus
        assert val==p*u
        assert v==1-30*(n-1) and v%2
    print("exact 12-prime panel",K,e,"surviving lattice lower bound",total-loss)
    print("witness root",s)
    print("prime, second digit, independent divided value",[(p,m,u) for p,m,u,_ in vals])


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--scan",action="store_true")
    args=parser.parse_args()
    small_controls()
    check_panel()
    if args.scan:
        count=0; best=None
        for K in range(37,137):
            for e in range(4,14):
                if K>e*17 or K<e*5:
                    continue
                r=panel(K,e)
                if not r:
                    continue
                count+=1
                score=len(r[6]),r[3]-r[4]
                if best is None or score>best[0]:
                    best=(score,r)
                    print("record",r,flush=True)
        print("panels",count)


if __name__=="__main__":
    main()
