#!/usr/bin/env python3
"""Check a single absolute cut against an immutable, already verified seal."""
from argparse import ArgumentParser
from hashlib import file_digest
from pathlib import Path
from random import Random
from flint import fmpz, fmpz_poly
from check_packet_collision_ledger import full_part,helper

def exact_carrier(m,j,s):
    return m.gcd((j % m)*(s % m) % m)

def sha(p):
    with p.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()

def tests():
    rng=Random(231)
    for _ in range(1024):
        m=fmpz(rng.randrange(1,10**8))
        j=fmpz(rng.randrange(-10**9,10**9))
        s=fmpz(rng.randrange(1,10**9))
        g=exact_carrier(m,j,s)
        assert g==m.gcd(j*s)
        assert (g==1)==(m.gcd(j)==m.gcd(s)==1)
    print('1024 exact combined/individual gcd controls')

if __name__=='__main__':
    p=ArgumentParser(__doc__)
    p.add_argument('tensor_helper',type=Path,nargs='?')
    p.add_argument('--degree',default=53361,type=int)
    p.add_argument('--conductor',type=int)
    p.add_argument('--sealed',type=Path)
    p.add_argument('--sealed-sha256')
    p.add_argument('--packet',type=Path)
    p.add_argument('--packet-sha256')
    p.add_argument('--extend',type=Path)
    a=p.parse_args()
    if a.sealed is None:
        tests()
    else:
        assert a.tensor_helper and a.packet and a.conductor
        assert a.degree%a.conductor==0 and a.conductor>1
        assert sha(a.sealed)==a.sealed_sha256 and sha(a.packet)==a.packet_sha256
        T=helper(a.tensor_helper)
        n,P=T.read_record(a.sealed)
        d,R=T.read_record(a.packet)
        assert n==a.degree and d==a.conductor and len(P)==1 and len(R)==2
        assert all(f.degree()<=0 for f in P+R)
        s=P[0][0];w,j=(f[0] for f in R)
        assert s>0 and w
        assert T.modular_packet_controls(n,d,(w,j))>=2
        m=abs(w)//full_part(abs(w),2*n)
        g=exact_carrier(m,j,s)
        print('carrier bit length',g.bit_length(),'digest',T.digest(g),flush=True)
        if g==1:
            print('combined, internal, and cross gcd = 1',flush=True)
            if a.extend:
                T.write_record(a.extend,n,(fmpz_poly([m*s]),))
                print('new seal tensor SHA-256',sha(a.extend),flush=True)
        else:
            print('nonunit carrier; the support has not been established by this test')
            raise SystemExit(1)
