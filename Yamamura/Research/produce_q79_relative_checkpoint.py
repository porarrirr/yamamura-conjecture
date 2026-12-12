from math import lcm
from pathlib import Path
from struct import pack
from hashlib import sha256
from flint import fmpz_poly
from check_q79_relative_base import Packet, folded, relative_constant_channel, exact_norm_dual

q=79;n=q*q;L=lcm(*range(1,n+1))
W,J=exact_norm_dual(q,folded(n,q,L),fmpz_poly([1]))
print('lower norm',W.bit_length(),'internal gcd',W.gcd(J),flush=True)
R=Packet(n)
a,b=relative_constant_channel(R,(R.reduce(folded(n,n,L)),fmpz_poly([1])),q)
def put(f,z):
    z=int(z);l=(z.bit_length()+8)//8
    f.write(pack('<I',l));f.write(z.to_bytes(l,'little',signed=True))
with open('relative-6241.tmp','wb') as f:
    put(f,q)
    for u in (a,b):
        put(f,u.length())
        for z in u.coeffs():put(f,z)
Path('relative-6241.tmp').replace('relative-6241.bin')
print('saved',Path('relative-6241.bin').stat().st_size,sha256(Path('relative-6241.bin').read_bytes()).hexdigest(),flush=True)
