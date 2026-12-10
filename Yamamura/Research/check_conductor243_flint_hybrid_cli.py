"""Cross-check both interchange directions on a toy composite modulus."""
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import subprocess
import sys
import tempfile

from check_conductor243_flint_resume import pack_raw, process


def primitive(p):
    assert p > 2 and (p-1)%243==0 and all(p%k for k in range(2,isqrt(p)+1))
    return next(r for a in range(2,p) if pow((r:=pow(a,(p-1)//243,p)),81,p)!=1)


def main():
    binary=str(Path(sys.argv[1]).resolve())
    p,q=487,1459
    r,s=primitive(p),primitive(q)
    mod=p*q
    assert pow(mod%7,3,7)==6
    def crt(a,b):
        return a+p*((b-a)*pow(p,-1,q)%q)

    y=crt(pow(r,81,p),pow(s,81,q))
    F=[-y,1]+[0]*241
    for i in range(240):
        c=(i*i*137+17*i+23)%2741-1370
        F[i]-=c
        F[i+3]+=c
    def ev(a,x,m):
        value=0
        for c in reversed(a):
            value=(value*x+c)%m
        return value
    # Force one nonunit branch while preserving the canonical cube root.
    delta=crt(-ev(F,r,p)*pow(pow(r,3,p)-1,-1,p)%p,0)
    F[0]-=delta
    F[3]+=delta
    F=[v%mod+mod for v in F]

    def norm_mod(branch,root,prime):
        value=1
        for k in range(branch,243,3):
            value=value*ev(F,pow(root,k,prime),prime)%prime
        return value

    with tempfile.TemporaryDirectory(prefix="yamacub-hybrid-") as d:
        d=Path(d)
        upper,fold=d/"U",d/"fold"
        ub=b"".join(pack_raw(mod))
        fb=b"YAMARAM 26040609 243\n"+b"".join(x for v in F for x in pack_raw(v))
        upper.write_bytes(ub)
        fold.write_bytes(fb)
        for branch in (1,2):
            z=y if branch==1 else (-1-y)%mod
            def start(R):
                return R([(F[i]-F[i+162]+z*(F[i+81]-F[i+162]))%mod for i in range(81)])
            native_first, python_first, one_shot=(d/f"{n}-{branch}" for n in ("native","python","one"))
            identity=sha256(ub).hexdigest()+"-"+sha256(fb).hexdigest()+"-"+str(branch)
            def native(path,steps):
                return subprocess.run([binary,str(upper),str(fold),str(branch),"7","--fast",
                                       "--journal",str(path),"--steps",str(steps)],
                                      check=True,text=True,capture_output=True).stdout
            assert "INCOMPLETE" in native(native_first,4)
            v=process(native_first,identity,mod,z,start,12)
            assert v==crt(norm_mod(branch,r,p),norm_mod(branch,s,q))
            assert gcd(v,mod)==(p if branch==1 else 1)
            assert process(python_first,identity,mod,z,start,10) is None
            assert "gcd_bits=" in native(python_first,6)
            assert "gcd_bits=" in native(one_shot,16)
            assert native_first.read_bytes()==python_first.read_bytes()==one_shot.read_bytes()
            print(f"branch {branch}: both hybrid directions and native one-shot identical; exact gcd={gcd(v,mod)}")


if __name__=="__main__":
    main()
