"""Independent near-root torsion and short-window controls (SymPy 1.14)."""
from collections import Counter
from itertools import combinations_with_replacement
from math import isqrt, lcm
import argparse
import resource
import time

from sympy import Poly, Symbol, divisors, factorint, isprime, primerange

X = Symbol("X")


def P(f,p):
    return Poly(f,X,modulus=p)


def hmax(s):
    # floor(s^(21/40)), without floating point or a one-step boundary error.
    n=s**21
    lo,hi=0,1<<((n.bit_length()+39)//40)
    while hi-lo>1:
        m=(hi+lo)//2
        if m**40<=n:
            lo=m
        else:
            hi=m
    return lo


def order(n,q,factors):
    assert n%q
    d=q-1
    for l in factors:
        while d%l==0 and pow(n,d//l,q)==1:
            d//=l
    assert pow(n,d,q)==1
    return d


def q3(n):
    k=n.bit_length()-1
    return 6*2**k<=4*n<7*2**k


def windows(limit):
    alist=(1,3,5,9)
    lim=9*limit+hmax(9*limit)+1
    prime_list=list(primerange(3,lim+1))
    prime_set=set(prime_list)
    lo_examples=[]
    caps=Counter()
    t0=time.monotonic()
    tau_limit=hmax(9*limit)**2
    tau=[0]*(tau_limit+1)
    for k in range(1,tau_limit+1):
        for j in range(k,tau_limit+1,k):
            tau[j]+=1
    for i in range(1,len(tau)):
        tau[i]=max(tau[i],tau[i-1])
    for q in prime_list:
        if q>limit:
            break
        fac=factorint(q-1)
        for a in alist:
            if a%q==0:
                continue
            s=a*q
            H=hmax(s)
            if H>=q:
                continue
            caps["windows"]+=1
            if q3(s*s):
                caps["Q3 windows"]+=1
            gs={d:[] for d in divisors(q-1)}
            # Count all integer gaps for the order sieve, not just prime gaps.
            for h in range(1,H+1):
                gs[order(h,q,fac)].append(h)
            R=H*H//q+1
            for d in gs:
                S=[h for e in divisors(d) for h in gs[e]]
                assert len(S)**2<=d*R*tau[H*H]
                caps["order subgroup bounds"]+=1
                # Independently inspect the controlling product image on a small panel.
                if q<=79:
                    subset={(u*v)%q for u in S for v in S}
                    assert len(subset)<=d and all(pow(v,d,q)==1 for v in subset)
            near=[s+h for h in range(1,H+1) if s+h in prime_set]
            exceptional=[p for p in near if pow(p,q-1,q*q)==1]
            span=(s+H)**2-s*s
            exact_products={p*r for p,r in combinations_with_replacement(exceptional,2)}
            assert len(exact_products)==len(exceptional)*(len(exceptional)+1)//2
            residues={v%(q*q) for v in exact_products}
            assert all(pow(v,q-1,q*q)==1 for v in residues)
            assert len(exact_products)<=(q-1)*(span//(q*q)+1)
            if span<q*q:
                assert len(residues)==len(exact_products)
                caps["one-period pair bounds"]+=1
            caps["prime probes"]+=len(near)
            caps["exceptional lifts"]+=len(exceptional)
            if exceptional and len(lo_examples)<6:
                lo_examples.append((a,q,exceptional))
    return dict(caps),lo_examples,time.monotonic()-t0


def power(a,n,f):
    p=f.get_modulus()
    out=P(1,p)
    while n:
        if n&1:
            out=(out*a).rem(f)
        a=(a*a).rem(f)
        n//=2
    return out


def geom(n,f):
    p=f.get_modulus()
    u,v,h,j=P(1,p),P(0,p),P(X,p),P(1,p)
    while n:
        if n&1:
            u,v=(u*h).rem(f),(v+u*j).rem(f)
        h,j=(h*h).rem(f),(j+h*j).rem(f)
        n//=2
    return v


def unit_sign(n,K):
    p=K.get_modulus()
    E=int(K.resultant(geom(n,K)))%p
    if not E:
        return 0,0
    return E,1 if pow(E,(p-1)//2,p)==1 else -1


def actual_packets(a,q,p):
    assert isprime(q) and isprime(p) and a%q
    s=a*q
    h=p-s
    n=s*s
    b=n//p
    t=p-1-b
    assert h>0 and h%q and 2<=b<p and t>=1
    K=Poly.from_list([b*pow(i,-1,p)%p for i in range(b,0,-1)],X,modulus=p)
    Q=Poly.from_list([int(K.nth(i)) for i in range(b)],X,modulus=p).monic()
    x=P(X,p)
    one=P(1,p)
    def torsion(m):
        G=Q.gcd(power(x,m,Q)-one)
        return G.exquo(G.gcd(x-1))  # S_n does not vanish at 1 since p∤n
    low= torsion(a*a)
    mid= torsion(a*a*q)
    full=torsion(n)
    assert mid.gcd(low)==low and full.gcd(mid)==mid
    graph=Q.gcd(power(x,a*p,Q)-power(x,a*h,Q))
    assert mid.gcd(graph)==mid  # actual linkage, not just a synthetic graph
    f=order(h,q,factorint(q-1))
    exc=pow(p,q-1,q*q)==1
    if f>graph.degree()-(1 if graph.eval(1)%p==0 else 0):
        assert mid==low
    if not exc and q*f>b-1:
        assert full==mid
    val,sgn=unit_sign(n,K)
    assert (val==0)==bool(full.degree())
    return (low.degree(),mid.degree(),full.degree(),graph.degree(),f,exc,val,sgn,low.as_expr())


def order_three_lift_control():
    # Forward root 132; reciprocal-torsion gcd is X-48. The displayed
    # Teichmuller lift is sufficient modulo p^2, not a rational cube root.
    s,p,n,x0=165,181,165**2,132
    m=p*p
    z=pow(x0,p,m)
    assert q3(n) and n<m and n%p and n%3==0
    assert z==313 and pow(z,3,m)==1 and z%p==x0 and z%p!=1
    grouped=[0,0,0]
    direct=p
    root_power=1
    for j in range(1,n+1):
        # Two arithmetic routes to the same exact coefficient modulo p^2.
        c=pow(j//p,-1,m) if j%p==0 else p*pow(j,-1,p)
        d=pow(j//p,-1,m) if j%p==0 else p*pow(j,-1,m)
        grouped[j%3]=(grouped[j%3]+c)%m
        root_power=root_power*z%m
        direct=(direct+d*root_power)%m
    scaled=(p+sum(grouped[r]*pow(z,r,m) for r in range(3)))%m
    assert grouped==[31424,9640,22188]
    assert scaled==direct==13213==73*p and scaled%m
    return n,p,z,grouped,scaled,2-n


def stationary_family_control():
    p,b,B=181,150,27225
    K=Poly.from_list([b*pow(j,-1,p)%p for j in range(b,0,-1)],X,modulus=p)
    x=P(X,p)
    fac=K.factor_list()[1]
    degree_profile=sorted((f.degree(),m) for f,m in fac)
    assert degree_profile==[(1,1),(1,2),(4,1),(25,1),(117,1)]
    split=1
    check=P(1,p)
    for f,m in fac:
        d=f.degree()
        split=lcm(split,d)
        # This divisibility suffices to certify the common field of roots,
        # independently of an irreducibility claim for the returned factor.
        assert not (power(x,p**d,f)-x).rem(f)
        check*=f**m
    assert check==K and split==11700
    def checks(s,e,check_common):
        n=s*s
        assert s%2 and s%p and q3(n) and n//p**(e-1)==B
        if check_common:
            G=K.gcd(power(x,n,K)-1)
            assert G.exquo(G.gcd(x-1))==P(X-132,p)
        val=1-e*(n-1)
        assert val%2
        return n,val
    assert checks(5405571,5,True)==(29220197836041,-146100989180199)
    e=23406
    width=2*p*(p**split-1)
    start=1+isqrt(B*p**(e-1)-1)
    s=165+((start-165+width-1)//width)*width
    assert s%width==165
    n,_=checks(s,e,False)  # residue modulo p^split-1 supplies the common-root equality
    assert n.bit_length()==175549 and 10**52845<=n<10**52846
    assert (13213-p)%(p*p)==72*p
    return degree_profile,split,(5,5405571,29220197836041),(e,n.bit_length(),52846)


def step(states,p):
    out=Counter()
    for (i,j,k),v in states.items():
        if i:
            out[i+1,j,k]+=i*v
            out[i,j,k]-=i*v
        if j:
            out[i,j-1,k+1]+=j*v
            out[i+1,j-1,k]-=j*v
    return {idx:v%p for idx,v in out.items() if v%p}


def null_vector(columns,p):
    echelon={}
    for i, col in enumerate(columns):
        row=col[:]
        expr={i:1}
        for j,(base,past) in sorted(echelon.items()):
            c=row[j]
            if c:
                row=[(x-c*y)%p for x,y in zip(row,base)]
                for k,e in past.items():
                    expr[k]=(expr.get(k,0)-c*e)%p
        if not any(row):
            return expr
        j=next(k for k,v in enumerate(row) if v)
        inv=pow(row[j],-1,p)
        echelon[j]=([w*inv%p for w in row],{k:e*inv%p for k,e in expr.items()})
    raise AssertionError("constraint matrix was supposed to have positive nullity")


def test_simultaneous(p,a,h,t,A,B,C,M):
    assert A*B<p and a*M*(A+t*B+(h+1)*(C+M))<A*B*C
    x=P(X,p)
    def H(n):
        return Poly.from_list([pow(i,-1,p) for i in range(n,0,-1)]+[0], X,modulus=p)
    L=H(p-1)
    T=H(t)
    monos=[(i,j,z) for i in range(A) for j in range(B) for z in range(C)]
    poly_cols=[]
    for mono in monos:
        states={mono:1}
        groups=[]
        for k in range(M):
            reduced=[P(0,p) for _ in range(a)]
            for (i,j,z),c in states.items():
                q,r=divmod(z,a)
                reduced[r]+=c*x**(i+h*a*q)*T**j
            assert all(g.degree()<=A+t*B+(h+1)*(C+k)-1 for g in reduced if g)
            groups.extend(reduced)
            states=step(states,p)
        poly_cols.append(groups)
    ds=[max(col[k].degree() for col in poly_cols) for k in range(a*M)]
    cols=[[int(groups[k].nth(i))%p for k in range(a*M) for i in range(ds[k]+1)]
          for groups in poly_cols]
    recipe=null_vector(cols,p)
    psi=sum((recipe.get(m,0)*x**(i+p*z)*L**j for m,(i,j,z) in enumerate(monos)
             if recipe.get(m,0)),P(0,p))
    assert psi
    q=L-T
    G=q.gcd(power(x,a*p,q)-power(x,a*h,q)).sqf_part()
    G=G.exquo(G.gcd(x*(x-1)))
    assert not psi.rem(G**M)
    return (p,a,h,t,psi.degree(),G.degree())


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--limit",type=int,default=10000)
    args=parser.parse_args()
    start=time.monotonic()
    print("Windows:",windows(args.limit),flush=True)
    params=[(101,1,1,2,17,3,3,2),(101,3,2,3,23,4,4,2),
            (107,2,3,4,23,4,4,2),(101,4,2,3,31,3,5,1),(29,2,1,2,9,3,8,2)]
    print("Simultaneous auxiliary controls:",[test_simultaneous(*row) for row in params],flush=True)
    fixtures=[(1,5,7),(1,7,11),(1,29,31),(1,41,47),(1,59,67),
              (3,7,23),(3,19,59),(5,7,37),(7,11,79),(15,11,181)]
    for a,q,p in fixtures:
        res=actual_packets(a,q,p)
        print("Packet",a,q,p,res,flush=True)
        if p==181:
            assert res[:8]==(1,1,1,1,5,False,0,0) and res[-1]==X-48
    print("Order-three lift:",order_three_lift_control(),flush=True)
    print("Stationary lift and finite band controls:",stationary_family_control(),flush=True)
    print("seconds, peak RSS KiB:",time.monotonic()-start,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__=="__main__":
    main()
