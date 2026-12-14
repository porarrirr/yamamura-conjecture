"""Exact finite controls for research/strategies/cm-dyadic-sign.md.

Run with Python 3.12, standard library, assertions enabled. No factorization
of a large integer or assumption of primality in the exceptional-range test.
"""

from math import isqrt

def is_prime(q):
    return q>1 and all(q%a for a in range(2,isqrt(q)+1))

def check_word(q,actual=False):
    N=(q-1)&-(q-1)
    m=N//2
    h=(q-1)//N
    n=q*q
    M=1<<(n.bit_length()-1)
    if h==1 or not 6*M<4*n<7*M: return None
    g=next(i for i in range(2,q) if pow(i,(q-1)//2,q)==q-1)
    H={i for i in range(1,q) if pow(i,h,q)==1}
    J={pow(g,i,q)*r%q for r in H for i in range(m)}
    assert len(J)==(q-1)//2 and all((q-j) not in J for j in J)
    def order(k):
        f=1
        while pow(k,f,q) not in H: f*=2
        return f
    f,e=order(2),order(3)
    full=set(range(1,q))
    def act(s,k):return {j*k%q for j in s}
    v=act(J,M//2)^act(J,-3*M//4)
    if f>=2:
        t=set()
        for i in range(f//2):
            t^=act(v,pow(2,i,q))
    else: t=v
    if f>=4:
        if e>f: assert t and t!=full
        else: assert t==(set() if e==f else full)
    elif f==2:
        if e>2: assert t and t!=full
        else: assert t==(full if e==2 else set())
    else:
        if e>2: assert v and v!=full
        else: assert v==(full if e==1 else set())
    if actual:
        # Direct multiplication modulo 8 in the cyclic group ring.
        # Since h>1, products of root-of-unity factors are trivial.
        # Each rational c_j=M/j has denominator odd after cancellation.
        result=[]
        for d in [q,n]:
            terms={}
            for j in range(1,n+1):
                low=j & -j
                c=(M//low*pow(j//low,-1,8))%8
                if not c: continue
                k=(j-M)%d
                terms[k]=(terms.get(k,0)+c)%8
            assert terms[0]==1
            product={0:1}
            inds=[r for r in range(1,d) if r%q in J]
            for r in inds:
                new=dict(product)
                for i,a in terms.items():
                    if i:
                        for j,b in product.items():
                            if a*b%8:
                                k=(r*i+j)%d
                                new[k]=(new.get(k,0)+a*b)%8
                product={i:c for i,c in new.items() if c}
            # Remove top lift to reduce mod Phi_d.
            red=[(product.get(i,0)-product.get(i%(d//q)+d-d//q,0))%8 for i in range(d-d//q)]
            result.append(red)
        assert all(k==0 for k in result[1][1:]) and result[1][0] in (1,5)
        # b raised to any orientation mask of odd weight contributes same scalar.
        whole=[c*result[1][0]%8 for c in result[0]]
        expected=[((-1 if j==0 else 0)+4*((j in v)-((q-1) in v)))%8 for j in range(q-1)]
        assert whole==expected,(q,whole,expected)
        print('direct',q,N,h,f,e, 'upper',result[1][0])
    return (min(f,4), 'excl' if e>max(2,f) else 'eq' if e==f else 'diff')


def check_boundary():
    # Repeated integer words represent distinct places with multiplicity
    # equal to their common residue degree; work modulo 4.
    from itertools import product
    count=0
    for N in (2,4,8):
        m=N//2
        for row in product(range(4),repeat=N):
            if any((row[i]-row[i+m])%2 for i in range(m)): continue
            for f in (1,2,4,8):
                if f>N or row[:N//f]*f!=row: continue
                summand=(sum(row)//2+sum(row[:m]))%2
                mismatch=sum((row[i+m]-row[i])%4==2 for i in range(m))%2
                assert summand==mismatch
                if f!=1: assert not mismatch
                count+=1
    assert count==4468
    print("boundary",count)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O: this check needs assertions")
    check_boundary()
    from collections import Counter
    c=Counter()
    for q in range(5,5001,2):
        if not is_prime(q):continue
        v=check_word(q,actual=q<=83)
        if v: c[v]+=1
    assert sum(c.values())==133
    print(sum(c.values()),c)

    count=0
    for k in range(13,1280):
        for h in range(3,20*k,6):
            q=(h<<k)+1
            if q<10**6 or h>42*q.bit_length()//5+17: continue
            n=q*q
            M=1<<(n.bit_length()-1)
            if not 6*M<4*n<7*M: continue
            a,r=divmod(8*h,k)
            if a*h.bit_length()<k: continue
            count+=1
            assert ((-h)**a-(1<<r))%q
    assert count==37537
    print("congruence-exclusions",count)
