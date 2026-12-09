from check_p83_harmonic_tree import Blocks
from math import isqrt
from time import monotonic

def has_odd_power(n):
    bits=n.bit_length()
    for e in range(3,bits+1,2):
        if any(e%d==0 for d in range(3,isqrt(e)+1,2)):continue
        lo=1;hi=1<<((bits+e-1)//e)
        while hi-lo>1:
            x=(hi+lo)//2
            v=x**e
            if v==n:return True
            if v<n:lo=x
            else:hi=x
    return False

def main():
    t=monotonic();p=83;ok,l,nodes=Blocks(p,340).tree();assert (ok,l,len(nodes))==(True,339,43038)
    bad=[n for n,v in nodes if n%4==3 and v==p*p-p]
    deep=[n for n,v in nodes if n%4==3 and n%p and v==0]
    assert (len(bad),len(deep))==(143,149)
    for ns in [bad,deep]:
        assert all(not has_odd_power(n) for n in ns)
    sm=eu=0;eligible=[]
    for n in deep:
        if any(n%d==0 and n!=d for d in range(3,1000,2)):sm+=1;continue
        if pow(p,(n-1)//2,n)!=n-1:eu+=1;continue
        eligible.append(n)
    print('odd powers: none; deep prime exclusions',sm,eu,'eligible',eligible,'seconds',monotonic()-t,flush=True)
if __name__=='__main__':main()
