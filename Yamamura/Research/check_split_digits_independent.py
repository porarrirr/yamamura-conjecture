#!/usr/bin/env python3
"""Independent Hensel/Horner replay of the actual divided unit digits.

Uses only the Python standard library. This is independent of the forward
power, Frobenius-lift and inverse-sieve implementation in the main checker.
It verifies the first nonzero local digits, not the complete contact gcd.
"""
from time import monotonic

def replay(q, p, roots, expected):
    n = q*q
    b, tail = divmod(n, p)
    modulus = p*p
    lifts = []
    for root in roots:
        correction = ((1-pow(root,q,modulus))//p)*pow(q*pow(root,q-1,p),-1,p)%p
        lift = root+p*correction
        assert pow(lift,q,modulus)==1 and lift%p==root
        lifts.append(lift)
    # Horner, evaluated backwards. This does not use the producer's
    # forward-power arrays, linear inverse sieve, or Frobenius lift.
    whole = [0]*len(roots)
    partial = [0]*len(roots)
    for j in range(p-1,0,-1):
        inv=pow(j,-1,p)
        for k,root in enumerate(roots):
            whole[k]=(whole[k]+inv)*root%p
            if j<=tail:
                partial[k]=(partial[k]+inv)*root%p
    divisible = [0]*len(roots)
    geometric = [0]*len(roots)
    for j in range(b,0,-1):
        inv=pow(j,-1,modulus)
        for k,root in enumerate(roots):
            divisible[k]=(divisible[k]+inv)*lifts[k]%modulus
            geometric[k]=(geometric[k]*root+1)%p
    answer=[]
    for k,root in enumerate(roots):
        z=(p+divisible[k]+p*(whole[k]*geometric[k]+pow(root,b,p)*partial[k]))%modulus
        assert z%p==0
        answer.append(z//p)
    assert answer==expected,(q,p,answer)
    print(q,p,'lifts',lifts,'digits',answer)

if __name__ == '__main__':
    t=monotonic()
    replay(7307,102299,[64415,82597],[33108,93088])
    replay(121607,729643,[596920,584262],[265461,489549])
    assert 14956**2 % 102299 == 56322
    assert 322272**2 % 729643 == 398078
    print('Independent Hensel/Horner PASS',round(monotonic()-t,3),'s')
