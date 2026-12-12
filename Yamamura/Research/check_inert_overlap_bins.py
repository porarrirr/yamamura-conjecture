"""Lift a singleton chart through actual binomial fibres over a composite modulus."""
from math import gcd
from pathlib import Path
from sys import argv
from time import monotonic
from flint import fmpz
from sympy import divisors
from check_mixed_inert_packet_overlap import N, folded, saturate
from mixed_inert_composite_gcd import CompositeCut, Nonunit
from mixed_inert_pseudo_cut import PseudoCut


def phase(D,g,s,k,Q,r,c):
    T=PseudoCut(Q) if "--pseudo" in argv else CompositeCut(Q)
    M=T.M
    rho=M(r)**(33//g*k)
    powers=[M(1)]
    for j in range(1,g):
        powers.append(powers[-1]*rho)
    v=[M(0)]*s
    # Powers of rho are units and rho^g=1; use one fold for all phases.
    for j,a in enumerate(c):
        v[j%s]=v[j%s]+M(a)*powers[j//s]
    b=[0]*(s+1); b[0]=-int(rho); b[-1]=1
    B=T.R(b)
    if D%7==0:
        m=s//7
        # exact quotient by X^m - rho^(7^-1 mod g)
        root=rho**pow(7,-1,g) if g>1 else M(1)
        p=[0]*(s-m+1)
        for j in range(7):
            p[m*j]=int(root**(6-j))
        B=T.R(p)
    degree=T.certify(B,[int(a) for a in v])
    return degree,T.steps


def one_conductor(Q,r,d):
    before=Q
    g=gcd(d,33);s=d//g
    c=folded(d)
    tick=monotonic()
    steps=0
    for k in range(g):
        if gcd(k,g)!=1:
            continue
        while True:
            try:
                h,l=phase(d,g,s,k,Q,r,c)
                steps+=l
                if h!=0:
                    raise RuntimeError(f'common roots modulo the whole surviving modulus in d={d}, phase={k}, h={h}')
                break
            except Nonunit as e:
                # This removes all prime powers on any nonunit pivot, even if
                # some are false positives; no removed prime is ever certified.
                Q=saturate(Q,e.value)
                print('pivot support',d,k,e.value.bit_length(),Q.bit_length(),flush=True)
                if Q==1:
                    raise RuntimeError('support exhausted')
    print('cross conductor',d,'fibre',s,'gcd steps',steps,'seconds',round(monotonic()-tick,2),
          'changed',Q!=before,'odd support remains',not Q.is_square(),flush=True)
    return Q


if __name__=='__main__':
    W,Q,r=[fmpz(int(s,16)) for s in Path('/tmp/yam33-chart.hex').read_text().splitlines()]
    start=monotonic()
    picks=[int(v) for v in argv[1:] if v!="--pseudo"] or [int(d) for d in divisors(N) if d not in (1,33)]
    for d in picks:
        assert N%d==0 and d not in (1,33)
        Q=one_conductor(Q,r,d)
    print('cross safe bits',Q.bit_length(),'nonsquare',not Q.is_square(),'seconds',monotonic()-start,flush=True)
